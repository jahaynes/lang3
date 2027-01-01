/-
  What the optimiser does to a loop (compiler-lib/src/Optimisation/LoopState.hs). One that takes
  its state apart is given the fields, and makes the state again if it needs it whole:

      go (a, b) x   ~>   go' a b x     where go' starts with let st = (a, b)

  So the same cell is made, but by the call instead of before it, and so in the call's arena. Here
  that's `R : Moves`, which says any cells of what any function is given, and `evalWith R` is a
  run that makes them again. Whatever R is:

  - `moved_safe`: nothing faults or leaks, and what's given back is in no arena that's been freed
  - `moved_same`: it does the same, and gives the same but for where it is.

  That's for what's ordinary. A linear cell isn't in an arena, so it's the same one whether it's
  made just before a call or first thing in it, and there's nothing to prove. That's if the call is
  all that it's made for. One that something else has to view first is still made, and if the call
  isn't given it, nobody frees it: `abandoned`.
-/
import Soundness
namespace Core

variable {D : Data} {P : Prog} {R R' : Moves}

/-! ## The same but for where it is -/

def Val.shape : Val → Val
  | .int z => .int z
  | .con (.rgn _) tag fs => .con (.rgn 0) tag fs.shape
  | .con (.lin _) tag fs => .con (.lin 0) tag fs.shape
  | .clo _ as δ env m fs i => .clo 0 (as.map fun _ => 0) δ env.shape m fs i
  | .fn c δ => .fn c δ
  | .nil => .nil
  | .cons v r => .cons v.shape r.shape

def Memo.shape : Memo → Memo
  | .done v => .done v.shape
  | m => m

/-- They've said the same, and made the same top-level values. -/
def St.alike (s s' : St) : Prop := s.log = s'.log ∧ ∀ g δ, (s.tops g δ).shape = (s'.tops g δ).shape

/-- Neither faults and they do the same, or one does. -/
def Res.agree : Res → Res → Prop
  | .fault, _ | _, .fault | .timeout, .timeout => True
  | .abort l, .abort l' => l = l'
  | .ok s v, .ok s' v' => s.alike s' ∧ v.shape = v'.shape
  | _, _ => False

theorem agree_fault : ∀ r : Res, r.agree .fault
  | .timeout | .fault | .abort _ | .ok _ _ => trivial

theorem again_shape {cur} : ∀ {v : Val} {m}, (v.again cur m).shape = v.shape
  | .int _, _ | .nil, _ | .fn _ _, _ | .clo _ _ _ _ _ _ _, _ => rfl
  | .con (.rgn _) _ _, _ | .con (.lin _) _ _, _ => by simp [Val.again, Val.shape, again_shape]
  | .cons _ _, _ => by simp [Val.again, Val.shape, again_shape]

theorem get_shape : ∀ {v : Val} {i}, v.shape.get i = (v.get i).map Val.shape
  | .cons _ _, 0 => rfl
  | .cons _ r, i + 1 => get_shape (v := r) (i := i)
  | .int _, _ | .nil, _ | .fn _ _, _ | .clo _ _ _ _ _ _ _, _ | .con (.rgn _) _ _, _ | .con (.lin _) _ _, _ => by simp [Val.shape, Val.get]

theorem app_shape : ∀ {v w : Val}, (v.app w).shape = v.shape.app w.shape
  | .cons _ r, _ => by simp [Val.shape, Val.app, app_shape (v := r)]
  | .int _, _ | .nil, _ | .fn _ _, _ | .clo _ _ _ _ _ _ _, _ | .con (.rgn _) _ _, _ | .con (.lin _) _ _, _ => by simp [Val.shape, Val.app]

theorem mask_shape : ∀ {v : Val} {m}, (v.mask m).shape = v.shape.mask m
  | .cons _ r, b :: m => by cases b <;> simp [Val.shape, Val.mask, mask_shape (v := r)]
  | .cons _ _, [] => rfl
  | .int _, _ | .nil, _ | .fn _ _, _ | .clo _ _ _ _ _ _ _, _ | .con (.rgn _) _ _, _ | .con (.lin _) _ _, _ => by simp [Val.shape, Val.mask]

theorem selves_shape {α as δ env n fs} : ∀ {m i}, (selves α as δ env n fs i m).shape = selves 0 (as.map fun _ => 0) δ env.shape n fs i m
  | 0, _ => rfl
  | m + 1, _ => by simp [selves, Val.shape, selves_shape (m := m)]

theorem pick_shape {v : Val} : ∀ {xs}, pick v.shape xs = (pick v xs).map Val.shape
  | [] => rfl
  | i :: xs => by
    simp only [pick, get_shape, pick_shape (xs := xs)]
    cases v.get i <;> cases pick v xs <;> rfl

theorem alike_get {v w : Val} (h : v.shape = w.shape) (i) :
    (v.get i = none ∧ w.get i = none) ∨ ∃ x y, v.get i = some x ∧ w.get i = some y ∧ x.shape = y.shape := by
  have := (get_shape (v := v) (i := i)).symm.trans ((by rw [h] : _ = _).trans (get_shape (v := w) (i := i)))
  cases a : v.get i <;> cases b : w.get i <;> simp_all
theorem alike_pick {v w : Val} (h : v.shape = w.shape) (xs) :
    (pick v xs = none ∧ pick w xs = none) ∨ ∃ x y, pick v xs = some x ∧ pick w xs = some y ∧ x.shape = y.shape := by
  have := (pick_shape (v := v) (xs := xs)).symm.trans ((by rw [h] : _ = _).trans (pick_shape (v := w) (xs := xs)))
  cases a : pick v xs <;> cases b : pick w xs <;> simp_all

/-- What two values have to be, if they're the same but for where they are. -/
inductive Alike : Val → Val → Prop
  | int : Alike (.int z) (.int z)
  | rgn : fs.shape = fs'.shape → Alike (.con (.rgn α) tag fs) (.con (.rgn α') tag fs')
  | lin : fs.shape = fs'.shape → Alike (.con (.lin l) tag fs) (.con (.lin l') tag fs')
  | clo : as.map (fun _ => 0) = as'.map (fun _ => 0) → env.shape = env'.shape → Alike (.clo α as δ env m fs i) (.clo α' as' δ env' m fs i)
  | fn : Alike (.fn c δ) (.fn c δ)
  | nil : Alike .nil .nil
  | cons : Alike (.cons v r) (.cons v' r')

theorem alike : ∀ {v w : Val}, v.shape = w.shape → Alike v w := by
  intro v w h
  cases v with
  | con p _ _ => cases p <;> cases w with
    | con q _ _ => cases q <;> simp [Val.shape] at h <;> (obtain ⟨rfl, h⟩ := h; constructor; exact h)
    | _ => simp [Val.shape] at h
  | clo => cases w with
    | con q _ _ => cases q <;> simp [Val.shape] at h
    | clo =>
      simp only [Val.shape, Val.clo.injEq] at h
      obtain ⟨_, h1, rfl, h2, rfl, rfl, rfl⟩ := h
      exact .clo h1 h2
    | _ => simp [Val.shape] at h
  | _ => cases w with
    | con q _ _ => cases q <;> simp [Val.shape] at h
    | _ =>
      first
      | (simp [Val.shape] at h; done)
      | (simp only [Val.shape, Val.int.injEq, Val.fn.injEq] at h; first | (subst h; constructor) | (obtain ⟨rfl, rfl⟩ := h; constructor) | constructor)
      | constructor

theorem agree_ite {c d : Prop} [Decidable c] [Decidable d] {r r' : Res} (h : c → d → r.agree r') :
    (if c then r else .fault).agree (if d then r' else .fault) := by
  by_cases x : c <;> by_cases y : d <;> simp only [x, y, ite_true, ite_false]
  · exact h x y
  · exact agree_fault _
  all_goals trivial
theorem agree_ite' {c d : Prop} [Decidable c] [Decidable d] {r r' : Res} (h : ¬c → ¬d → r.agree r') :
    (if c then .fault else r).agree (if d then .fault else r') := by
  by_cases x : c <;> by_cases y : d <;> simp only [x, y, ite_true, ite_false]
  · trivial
  · trivial
  · exact agree_fault _
  · exact h x y

/-- Dropping changes nothing that can be seen. -/
theorem dropVal_alike : ∀ {v s s'}, dropVal v s = some s' → s'.alike s
  | .int _, _, _, h | .nil, _, _, h | .clo _ _ _ _ _ _ _, _, _, h | .fn _ _, _, _, h => by simp [dropVal] at h; rw [h]; exact ⟨rfl, fun _ _ => rfl⟩
  | .con (.rgn _) _ fs, _, _, h => by
    simp only [dropVal] at h; split at h
    · exact dropVal_alike h
    · cases h
  | .con (.lin _) _ fs, _, _, h => by
    simp only [dropVal] at h; split at h
    · cases h
    · have a := dropVal_alike h; exact ⟨a.1, a.2⟩
  | .cons v r, _, _, h => by
    simp only [dropVal] at h; split at h
    · have a := dropVal_alike h; have b := dropVal_alike ‹dropVal v _ = _›
      exact ⟨a.1.trans b.1, fun g δ => (a.2 g δ).trans (b.2 g δ)⟩
    · cases h

/-- A copy is the same, wherever it's put. -/
theorem copyVal_alike {cur} : ∀ {v s s' v'}, copyVal cur v s = some (s', v') → s'.alike s ∧ v'.shape = v.shape
  | .int _, _, _, _, h | .nil, _, _, _, h => by simp [copyVal] at h; rw [h.1, ← h.2]; exact ⟨⟨rfl, fun _ _ => rfl⟩, rfl⟩
  | .clo _ _ _ _ _ _ _, _, _, _, h | .fn _ _, _, _, _, h => by simp [copyVal] at h
  | .con p _ fs, _, _, _, h => by
    simp only [copyVal] at h; split at h
    · split at h
      · rename_i e
        have := copyVal_alike e
        cases p <;> (cases h; exact ⟨this.1, by simp [Val.shape, this.2]⟩)
      · cases h
    · cases h
  | .cons v r, _, _, _, h => by
    simp only [copyVal] at h; split at h
    · split at h
      · cases h
        have a := copyVal_alike ‹copyVal cur v _ = _›; have b := copyVal_alike ‹copyVal cur r _ = _›
        exact ⟨⟨b.1.1.trans a.1.1, fun g δ => (b.1.2 g δ).trans (a.1.2 g δ)⟩, by simp [Val.shape, a.2, b.2]⟩
      · cases h
    · cases h

theorem St.alike.symm {s s' : St} (h : s.alike s') : s'.alike s := ⟨h.1.symm, fun g δ => (h.2 g δ).symm⟩
theorem St.alike.trans {a b c : St} (h : a.alike b) (h' : b.alike c) : a.alike c := ⟨h.1.trans h'.1, fun g δ => (h.2 g δ).trans (h'.2 g δ)⟩
theorem St.alike.mark {s s' : St} (h : s.alike s') {m m' : Memo} (e : m.shape = m'.shape) (g δ) : (s.mark g δ m).alike (s'.mark g δ m') :=
  ⟨h.1, fun g' δ' => by simp only [St.mark]; split; exact e; exact h.2 g' δ'⟩

/-! ## It does the same -/

theorem eval_agree : ∀ j {s s' cur cur' as as' δ env env' e}, s.alike s' → as.length = as'.length → env.shape = env'.shape →
    (evalWith R P j s cur as δ env e).agree (evalWith R' P j s' cur' as' δ env' e) := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ j ih =>
  intro s s' cur cur' as as' δ env env' e hs hl he
  have hm : ∀ {k}, (as.take k).map (fun _ => 0) = (as'.take k).map (fun _ => 0) := fun {k} => by
    simp [List.map_const', hl]
  cases e with
  | var i =>
    simp only [evalWith]
    rcases alike_get he i with ⟨a, b⟩ | ⟨v, w, a, b, h⟩ <;> simp only [a, b]
    · trivial
    · exact ⟨hs, h⟩
  | lit => exact ⟨hs, rfl⟩
  | glob => exact ⟨hs, rfl⟩
  | error => exact hs.1
  | lend => exact ih hs hl he
  | arith o i k =>
    simp only [evalWith]
    rcases alike_get he i with ⟨a, b⟩ | ⟨v, w, a, b, h⟩ <;> simp only [a, b]
    · trivial
    rcases alike_get he k with ⟨a, b⟩ | ⟨v', w', a, b, h'⟩ <;> simp only [a, b]
    · cases alike h <;> trivial
    cases alike h <;> cases alike h' <;> first | trivial | exact ⟨hs, rfl⟩
  | say i =>
    simp only [evalWith]
    rcases alike_get he i with ⟨a, b⟩ | ⟨v, w, a, b, h⟩ <;> simp only [a, b]
    · trivial
    cases alike h <;> first | trivial | exact ⟨⟨by simp [hs.1], hs.2⟩, rfl⟩
  | top g ds =>
    have h := hs.2 g (ds.sub δ)
    simp only [evalWith]
    cases a : s.tops g (ds.sub δ) <;> cases b : s'.tops g (ds.sub δ) <;> simp [a, b, Memo.shape] at h
    · cases P.top g with
      | none => trivial
      | some x =>
        have := ih (cur := 0) (cur' := 0) (as := []) (as' := []) (env := .nil) (env' := .nil) (δ := ds.sub δ) (e := x.2) (hs.mark (m := .busy) (m' := .busy) rfl g (ds.sub δ)) rfl rfl
        revert this; dsimp only
        cases evalWith R P j (s.mark g (ds.sub δ) .busy) 0 [] (ds.sub δ) .nil x.2 <;>
          cases evalWith R' P j (s'.mark g (ds.sub δ) .busy) 0 [] (ds.sub δ) .nil x.2 <;> try exact id
        rintro ⟨a, b⟩; exact ⟨a.mark (by simp [Memo.shape, b]) _ _, b⟩
    · exact hs.1
    · exact ⟨hs, h⟩
  | meth d m ds =>
    simp only [evalWith]
    cases d.sub δ <;> first | trivial | exact ⟨hs, rfl⟩
  | lam k m body => exact agree_ite fun _ _ => ⟨hs, by simp only [Val.shape, hm, mask_shape, he]⟩
  | locl k m body b => exact agree_ite fun _ _ => ih hs hl (by simp only [Val.shape, hm, mask_shape, he])
  | group _ k mask m fs b => exact agree_ite fun _ _ => ih hs hl (by simp only [app_shape, selves_shape, hm, mask_shape, he])
  | app k f xs =>
    simp only [evalWith]
    rcases alike_get he f with ⟨a, b⟩ | ⟨v, w, a, b, h⟩ <;> simp only [a, b]
    · trivial
    rcases alike_pick he xs with ⟨a, b⟩ | ⟨v', w', a, b, h'⟩ <;> simp only [a, b]
    · trivial
    cases callIn cur as k <;> cases callIn cur' as' k
    · trivial
    · trivial
    · exact agree_fault _
    cases alike h <;> try trivial
    · rename_i h1 h2
      exact agree_ite fun _ _ => ih hs (by simpa using congrArg List.length h1) (by simp only [app_shape, again_shape, selves_shape, h1, h2, h'])
    · rename_i c _
      dsimp only
      cases P.code c
      · trivial
      · exact ih hs rfl (by rw [again_shape, again_shape, h'])
  | call k g ds ms xs =>
    simp only [evalWith]
    rcases alike_pick he xs with ⟨a, b⟩ | ⟨v', w', a, b, h'⟩ <;> simp only [a, b]
    · trivial
    cases callIn cur as k <;> cases callIn cur' as' k
    · trivial
    · trivial
    · exact agree_fault _
    cases P.code (.glob g)
    · trivial
    · exact ih hs rfl (by rw [again_shape, again_shape, h'])
  | con lin tag xs =>
    simp only [evalWith]
    rcases alike_pick he xs with ⟨a, b⟩ | ⟨v', w', a, b, h'⟩ <;> simp only [a, b]
    · trivial
    cases lin
    · exact agree_ite fun _ _ => ⟨hs, by simp [Val.shape, h']⟩
    · exact ⟨⟨hs.1, hs.2⟩, by simp [Val.shape, h']⟩
  | case own i _ _ t f =>
    simp only [evalWith]
    rcases alike_get he i with ⟨a, b⟩ | ⟨v, w, a, b, h⟩ <;> simp only [a, b]
    · trivial
    cases alike h <;> try trivial
    · rename_i h'; exact agree_ite fun _ _ => ih hs hl (by rw [app_shape, app_shape, h', he])
    · rename_i h'; exact agree_ite' fun _ _ => ih (by cases own <;> exact ⟨hs.1, hs.2⟩) hl (by rw [app_shape, app_shape, h', he])
  | ifz i t f =>
    simp only [evalWith]
    rcases alike_get he i with ⟨a, b⟩ | ⟨v, w, a, b, h⟩ <;> simp only [a, b]
    · trivial
    cases alike h <;> first | trivial | exact ih hs hl he
  | lett _ e b =>
    have := ih (e := e) (cur := cur) (cur' := cur') (δ := δ) hs hl he
    simp only [evalWith]
    revert this
    cases evalWith R P j s cur as δ env e <;> cases evalWith R' P j s' cur' as' δ env' e <;>
      first | exact id | exact fun _ => agree_fault _ | exact fun _ => trivial | exact False.elim | skip
    rintro ⟨a, b⟩; exact ih a hl (by simp [Val.shape, b, he])
  | arena b =>
    have := ih (e := b) (cur := cur) (cur' := cur') (δ := δ) (s := { s with live := s.next :: s.live, next := s.next + 1 })
      (s' := { s' with live := s'.next :: s'.live, next := s'.next + 1 }) (as := as ++ [s.next]) (as' := as' ++ [s'.next]) hs (by simp [hl]) he
    simp only [evalWith]
    revert this
    cases evalWith R P j _ cur (as ++ [s.next]) δ env b <;> cases evalWith R' P j _ cur' (as' ++ [s'.next]) δ env' b <;> exact id
  | drop i =>
    simp only [evalWith]
    rcases alike_get he i with ⟨a, b⟩ | ⟨v, w, a, b, h⟩ <;> simp only [a, b]
    · trivial
    cases a : dropVal v s <;> cases b : dropVal w s'
    · trivial
    · trivial
    · exact agree_fault _
    · exact ⟨((dropVal_alike a).trans hs).trans (dropVal_alike b).symm, rfl⟩
  | copy i =>
    simp only [evalWith]
    rcases alike_get he i with ⟨a, b⟩ | ⟨v, w, a, b, h⟩ <;> simp only [a, b]
    · trivial
    cases a : copyVal cur v s <;> cases b : copyVal cur' w s'
    · trivial
    · trivial
    · exact agree_fault _
    · have a := copyVal_alike a; have b := copyVal_alike b
      exact ⟨(a.1.trans hs).trans b.1.symm, by rw [a.2, b.2, h]⟩

/-! ## For a whole program -/

/-- Whatever is made again, a program is as safe: `safety` is for any R. -/
theorem moved_safe (R : Moves) (hD : D.Ok) (hP : P.Ok D) {e τ ε} (h : HasTy D P none' [] 0 [] e τ ε []) (j : Nat) :
    match evalWith R P j .start 0 [] .nil .nil e with
    | .timeout => True
    | .fault => False
    | .abort log => .io ∉ ε → log = []
    | .ok s v => VT D P v τ ∧ s.live = [0] ∧ v.inside (· = 0) ∧ (∀ x, s.heap x = v.ids x) ∧ (∀ x, v.ids x ≤ 1) ∧ (.io ∉ ε → s.log = []) :=
  safety hD hP h j

/-- And it does the same: it says the same, stops after as many steps, and gives the same but for where it is. -/
theorem moved_same (R : Moves) (hD : D.Ok) (hP : P.Ok D) {e τ ε} (h : HasTy D P none' [] 0 [] e τ ε []) (j : Nat) :
    match eval P j .start 0 [] .nil .nil e, evalWith R P j .start 0 [] .nil .nil e with
    | .timeout, .timeout => True
    | .abort l, .abort l' => l = l'
    | .ok s v, .ok s' v' => s.log = s'.log ∧ v.shape = v'.shape
    | _, _ => False := by
  unfold eval
  have a := safety (R := fun _ _ => false) hD hP h j
  have b := safety (R := R) hD hP h j
  have c := eval_agree (P := P) (R := fun _ _ => false) (R' := R) j (s := .start) (s' := .start) (cur := 0) (cur' := 0) (as := []) (as' := [])
    (δ := .nil) (env := .nil) (env' := .nil) (e := e) ⟨rfl, fun _ _ => rfl⟩ rfl rfl
  revert a b c
  cases evalWith (fun _ _ => false) P j .start 0 [] .nil .nil e <;> cases evalWith R P j .start 0 [] .nil .nil e <;> intro a b c <;>
    first | exact a.elim | exact b.elim | exact c.elim | trivial | exact ⟨c.1.1, c.2⟩ | exact c

/-- A linear cell that's in use, and isn't the code's to free (it's in F), is still in use once that's run.
    So what's made for something to view, and then not given to the call that would use it up, is never freed. -/
theorem abandoned (hD : D.Ok) (hP : P.Ok D) {j Ψ δ n s cur as env Γ e τ ε Γ' F s' v l} (h : HasTy D P none' Ψ n Γ e τ ε Γ')
    (hδ : DT D P none' [] δ (.many Ψ)) (hn : as.length = n) (g : Good D P s.live F Γ env) (ok : s.Ok D P) (hc : cur ∈ s.live)
    (ha : ∀ a ∈ as, a ∈ s.live) (hh : ∀ x, s.heap x = owns Γ env x + F x) (hl : 0 < F l)
    (hr : evalWith R P j s cur as δ env e = .ok s' v) : s'.heap l = 1 ∧ v.ids l = 0 := by
  have := run (R := R) hD hP j h hδ hn g ok hc ha hh
  rw [hr] at this
  obtain ⟨_, _, _, d, _, f, _⟩ := this
  have := f l; have := d.once l
  omega

/-! It isn't true for want of anything to move: here a pair that's given to a function is made again, in
    the call's arena, which is number 1, and what's in it stays in arena 0. -/

def pairOf (R : Moves) : Res :=
  evalWith R ⟨fun _ => some (⟨fun _ _ => false, [], .nil, [], .int⟩, .var 0), fun _ => none, fun _ _ => none, fun _ => [], fun _ => [], fun _ => none⟩
    9 .start 0 [] .nil .nil (.lett false (.con false true []) (.lett false (.con false true [0]) (.arena (.call (some 0) 0 .nil [] [0]))))
example : (match pairOf fun _ _ => false with | .ok _ (.con (.rgn 0) true (.cons (.con (.rgn 0) true .nil) .nil)) => true | _ => false) = true := rfl
example : (match pairOf fun _ w => w == [0] with | .ok _ (.con (.rgn 1) true (.cons (.con (.rgn 0) true .nil) .nil)) => true | _ => false) = true := rfl

end Core

#print axioms Core.moved_safe
#print axioms Core.moved_same
#print axioms Core.abandoned
