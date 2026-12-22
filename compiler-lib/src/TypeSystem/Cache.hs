module TypeSystem.Cache ( cacheIn
                        , openCache
                        ) where

import Core.Module             (renderModuleName)
import Loader                  (LoadedModule (..))
import TypeSystem.CheckProgram (Cache, uncached)
import TypeSystem.Interface    (Interface (..))

import           Codec.Serialise        (deserialiseOrFail, serialise)
import           Control.Exception      (IOException, onException, try)
import           Control.Monad          (filterM, void)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import qualified Data.ByteString.Lazy as BL
import           Data.ByteString.Unsafe (unsafeUseAsCStringLen)
import           Data.List              (isPrefixOf)
import           Data.Time.Clock        (addUTCTime, getCurrentTime, nominalDay)
import           Foreign.Ptr            (castPtr)
import           GHC.Fingerprint        (Fingerprint, fingerprintData)
import           System.Directory       (XdgDirectory (XdgCache), createDirectoryIfMissing, getFileSize, getModificationTime,
                                         getXdgDirectory, listDirectory, removeFile, renameFile)
import           System.Environment     (getExecutablePath)
import           System.FilePath        ((<.>), (</>), isExtensionOf, takeFileName)
import           System.IO              (hClose, openBinaryTempFile)

-- | The user's cache, which every program shares, so the standard library is
-- checked once. What a module checks to depends on the compiler too, and its
-- version doesn't change each time it's built, so its executable stands for
-- it. In GHCi that's GHC, whatever has been loaded, so nothing is cached.
openCache :: IO (Cache IO)
openCache = fmap (either noCache id) . try $ do
    exe <- getExecutablePath
    if "ghc" `isPrefixOf` takeFileName exe
        then pure uncached
        else do
            built <- getModificationTime exe
            size  <- getFileSize exe
            dir   <- getXdgDirectory XdgCache "lang3"
            createDirectoryIfMissing True dir
            removeOld dir
            pure (cacheIn dir (show (exe, built, size)))
    where
    noCache :: IOException -> Cache IO
    noCache _ = uncached

-- | A cache in this directory, for the compiler this identifies. A module is
-- found by a hash of all that checking it depends on, so an entry is never out
-- of date, only unused. One that can't be read is as good as missing, and
-- it's no error if one can't be written. Errors aren't kept.
cacheIn :: FilePath -> String -> Cache IO
cacheIn dir compiler m deps checked = do
    key <- fingerprint (serialise (compiler, (lmName m, lmImports m, lmExports m, lmModule m), map ifaceHash deps))
    let file = dir </> C8.unpack (renderModuleName (lmName m)) <> "-" <> show key <.> extension
    found <- try (BS.readFile file) :: IO (Either IOException BS.ByteString)
    case either (const Nothing) (either (const Nothing) Just . deserialiseOrFail . BL.fromStrict) found of
        Just hit -> pure (Right hit)
        Nothing  -> do
            mapM_ (ignoringErrors . write file . serialise) checked
            pure checked
    where
    -- Renamed into place, so another compiler never reads half of one.
    write file bytes = do
        (temporary, h) <- openBinaryTempFile dir ("new" <.> extension)
        (BL.hPut h bytes >> hClose h >> renameFile temporary file)
            `onException` (hClose h >> removeFile temporary)

extension :: String
extension = "l3cache"

-- | Entries are never replaced, so those written over a month ago go. Any
-- still in use are written again.
removeOld :: FilePath -> IO ()
removeOld dir = ignoringErrors $ do
    now   <- getCurrentTime
    files <- map (dir </>) . filter (extension `isExtensionOf`) <$> listDirectory dir
    old   <- filterM (fmap (< addUTCTime (-30 * nominalDay) now) . getModificationTime) files
    mapM_ removeFile old

ignoringErrors :: IO () -> IO ()
ignoringErrors io = void (try io :: IO (Either IOException ()))

fingerprint :: BL.ByteString -> IO Fingerprint
fingerprint bytes = unsafeUseAsCStringLen (BL.toStrict bytes) (\(p, n) -> fingerprintData (castPtr p) n)
