module Store ( Later (..)
             , Store
             , fingerprint
             , keyFor
             , recall
             , remember
             , storeIn
             , stored
             , withStore
             ) where

import           Codec.Serialise          (Serialise (..), deserialise, deserialiseOrFail, serialise)
import           Control.Exception        (IOException, bracket, onException, try)
import           Control.Monad            (filterM, void)
import           Data.ByteString          (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import qualified Data.ByteString.Lazy as BL
import           Data.ByteString.Unsafe   (unsafeUseAsCStringLen)
import           Data.List                (isPrefixOf)
import           Data.Time.Clock          (addUTCTime, getCurrentTime, nominalDay)
import           Foreign.Ptr              (castPtr)
import           GHC.Fingerprint          (Fingerprint, fingerprintData)
import           System.Directory         (XdgDirectory (XdgCache), createDirectory, createDirectoryIfMissing, getFileSize,
                                           getModificationTime, getTemporaryDirectory, getXdgDirectory, listDirectory,
                                           removeDirectoryRecursive, removeFile, renameFile)
import           System.Environment       (getExecutablePath)
import           System.FilePath          ((<.>), (</>), isExtensionOf, takeFileName)
import           System.IO                (hClose, openBinaryTempFile, openTempFile)
import           System.IO.Unsafe         (unsafeDupablePerformIO)

-- | What's been worked out before, each thing by a hash of all it depends on.
-- So an entry is never out of date, only unused. One that can't be read, or is
-- damaged, is as good as missing, and it's no error if one can't be written.
data Store =
    Store { storeDirectory :: !FilePath
          , storeCompiler  :: !String
          }

-- | In this directory, for the compiler this identifies.
storeIn :: FilePath -> String -> Store
storeIn = Store

-- | The user's store, which every program shares, so the standard library is
-- compiled once; or if it's not wanted, or can't be used, one that's removed
-- afterwards. What anything compiles to depends on the compiler too, and its
-- version doesn't change each time it's built, so its executable stands for
-- it. In GHCi that's GHC, whatever has been loaded, so nothing is kept.
withStore :: Bool -> (Store -> IO a) -> IO a
withStore keep use = do
    kept <- if keep then try open else pure (Right Nothing) :: IO (Either IOException (Maybe Store))
    case kept of
        Right (Just store) -> use store
        _                  -> bracket temporaryDirectory removeDirectoryRecursive (\dir -> use (Store dir ""))
    where
    open = do
        exe <- getExecutablePath
        if "ghc" `isPrefixOf` takeFileName exe
            then pure Nothing
            else do
                built <- getModificationTime exe
                size  <- getFileSize exe
                dir   <- getXdgDirectory XdgCache "lang3"
                createDirectoryIfMissing True dir
                (probe, h) <- openTempFile dir ("probe" <.> extension)
                hClose h >> removeFile probe
                removeOld dir
                pure (Just (Store dir (show (exe, built, size))))

    temporaryDirectory = do
        (path, h) <- getTemporaryDirectory >>= \tmp -> openTempFile tmp "lang3"
        hClose h >> removeFile path >> createDirectory path
        pure path

-- | Of what kind of thing it is, and all it depends on.
keyFor :: Serialise a => Store -> String -> a -> Fingerprint
keyFor store kind x = fingerprint (storeCompiler store, kind, x)

fingerprint :: Serialise a => a -> Fingerprint
fingerprint = hash . BL.toStrict . serialise

hash :: ByteString -> Fingerprint
hash bytes = unsafeDupablePerformIO (unsafeUseAsCStringLen bytes (\(p, n) -> fingerprintData (castPtr p) n))

-- | An entry is its hash, to tell if it's damaged, and itself.
recall :: Serialise a => Store -> String -> Fingerprint -> IO (Maybe a)
recall store label key = do
    found <- try (BS.readFile (entry store label key)) :: IO (Either IOException ByteString)
    pure $ case BS.splitAt 32 <$> found of
        Right (sum', bytes) | sum' == checksum bytes -> either (const Nothing) Just (deserialiseOrFail (BL.fromStrict bytes))
        _                                            -> Nothing

remember :: Serialise a => Store -> String -> Fingerprint -> a -> IO ()
remember store label key x = ignoringErrors $ do
    (temporary, h) <- openBinaryTempFile (storeDirectory store) ("new" <.> extension)
    -- Renamed into place, so another compiler never reads half of one.
    (BS.hPut h (checksum bytes) >> BS.hPut h bytes >> hClose h >> renameFile temporary (entry store label key))
        `onException` (hClose h >> removeFile temporary)
    where
    bytes = BL.toStrict (serialise x)

checksum :: ByteString -> ByteString
checksum = C8.pack . show . hash

entry :: Store -> String -> Fingerprint -> FilePath
entry store label key = stored store label key extension

-- | Where a file goes that's not an entry, such as an object.
stored :: Store -> String -> Fingerprint -> String -> FilePath
stored store label key ext = storeDirectory store </> label <> "-" <> show key <.> ext

extension :: String
extension = "l3cache"

-- | Nothing is replaced, so what was written over a month ago goes. Anything
-- still in use is written again.
removeOld :: FilePath -> IO ()
removeOld dir = ignoringErrors $ do
    time  <- getCurrentTime
    files <- map (dir </>) . filter (\f -> any (`isExtensionOf` f) [extension, "o", "s"]) <$> listDirectory dir
    old   <- filterM (fmap (< addUTCTime (-30 * nominalDay) time) . getModificationTime) files
    mapM_ removeFile old

ignoringErrors :: IO () -> IO ()
ignoringErrors io = void (try io :: IO (Either IOException ()))

-- | Part of an entry that's only decoded if it's needed. The entry's hash has
-- been checked by then, so it can be.
data Later a = Later { now :: a }
    deriving (Eq, Show)

instance Serialise a => Serialise (Later a) where
    encode (Later x) = encode (BL.toStrict (serialise x))
    decode           = Later . deserialise . BL.fromStrict <$> decode
