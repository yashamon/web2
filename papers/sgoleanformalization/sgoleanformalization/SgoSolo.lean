/- SgoSolo.lean — the converse of the life theorem.

   SgoLife proves that a set of stones with two thin holes per group is
   safe: the opponent, moving alone, never captures a stone of it. This
   file proves the converse for positions: legal displays without
   q-stones (`Pos`). The two together:

   `safe_iff_alive`: in a position, a black stone lies in an alive set
   exactly when White alone, Black passing, never captures it.
   `converse_sgo`: White has a run of moves after which the black stones
   left form an alive set of the position. So he captures all the unsafe
   stones together.

   The proof is carried out on the classical move of Go with
   self-capture, `goMoveN`: on a position, a turn of SGo in which one
   player passes is that move (`onestage_right`, SgoStage1).
   `converse`, `safe_or_captured`: the statements at that level.

   The argument (an extremal position).
   `measure`: the black stones first, then the white stones counted
   down. `exists_min`: White can reach a position Q from which he cannot
   lower it.
   `Min.self`: from Q no move of White captures, and every move is a
   self-capture. So every neighbor of an empty point is a stone
   (`Min.nb_occ`), and a white group has one liberty, its root
   (`Min.only_lib`, `Min.root_unique`). The region of an empty point y
   is y with the white stones of root y (`lab`).
   `Min.swap`: if y is the root of the white stone x, White can reach a
   minimal position with y white and x empty, and nothing else changed.
   He plays y, the region empties, and he plays its other points except
   x in any order (`Fill.step`: every white group met has a liberty,
   because one can walk inside the region to x; a capture of black would
   lower the measure).
   `Thin`: a liberty y of a black group, every point of whose region is
   next to the group. `Min.thin_step`, `Min.two_thin`: every black group
   of Q has two thin liberties. If a liberty is not thin, a swap takes
   it away and keeps the other regions; if all are thin and there is
   only one, White plays it and captures.
   `Min.alive`: so the black stones of Q, with the regions as holes, are
   alive on Q. `converse`: and on the first position, with the regions
   that hold no black stone of it (`labA`); groups are captured whole
   (`Reach.black_adj`), and the first position is legal.

   The other color: apply the theorems to the color-swapped display
   (`Pos.swap`); `resolveTurn_swapD` exchanges the two players' runs.

   Not here: displays with q-stones, and displays in which a component
   has no liberty (standoffs). There the converse is false.
-/
import SgoLife
import SgoWit

open SgoGo SgoDisplay SgoInv SgoSwap

namespace SgoSolo

variable {n : Nat}

/-- A position: a legal display without q-stones. -/
structure Pos (A : Display n) : Prop where
  wfd : WFD A
  classical : IsClassical A
  legal : IsLegal A

theorem goMoveN_wfd (A : Display n) (c : DKind) (i : Nat) (B : Display n)
    (h : goMoveN n A c i = some B) : WFD B := by
  unfold goMoveN at h
  split at h
  · exact absurd h (by simp)
  · have hB := Option.some.inj h
    rw [← hB]
    split
    · exact SgoSwap.erasedN_size A c i
    · exact SgoSwap.afterCapN_size A c i

/-- One move of White alone, by the classical rule: the stone is
    placed; the black components without a liberty are removed; then
    the white component of the stone is removed if it has no liberty. -/
def Step (A B : Display n) : Prop := ∃ i, i < n*n ∧ goMoveN n A .w i = some B

theorem Step.pos {A B : Display n} (h : Step A B) (hA : Pos A) : Pos B := by
  rcases h with ⟨i, hi, hm⟩
  exact ⟨goMoveN_wfd A .w i B hm,
    goMoveN_classical A .w i B hA.classical (by intro h; cases h) hm,
    goMoveN_legal A .w i B hA.wfd hi (by intro h; cases h) hA.classical hA.legal hm⟩

/-- Any number of moves of White alone. -/
inductive Reach : Display n → Display n → Prop
  | refl (A : Display n) : Reach A A
  | step {A B C : Display n} : Reach A B → Step B C → Reach A C

theorem Reach.trans {A B C : Display n} (h1 : Reach A B) (h2 : Reach B C) :
    Reach A C := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact Reach.step ih hs

theorem Reach.pos {A B : Display n} (h : Reach A B) (hA : Pos A) : Pos B := by
  induction h with
  | refl => exact hA
  | step _ hs ih => exact hs.pos ih

/-- The number of stones of a kind. -/
def count (A : Display n) (k : DKind) : Nat :=
  ((allIdx n).filter fun p => kindAt A p == some k).length

theorem count_le (A : Display n) (k : DKind) : count A k ≤ n*n := by
  unfold count
  have h := List.length_filter_le (fun p => kindAt A p == some k) (allIdx n)
  have h2 : (allIdx n).length = n*n := by simp [allIdx]
  rw [h2] at h
  exact h

/-- The measure: the black stones first, then the white stones counted
    down. A move of White lowers it when it captures, or when it adds a
    stone and captures nothing. -/
def measure (A : Display n) : Nat :=
  count A .b * (n*n + 1) + (n*n - count A .w)

/-- White cannot lower the measure from Q. -/
def Min (Q : Display n) : Prop := ∀ Q', Reach Q Q' → measure Q ≤ measure Q'

/-- White can reach a position from which he cannot lower the measure. -/
theorem exists_min (A : Display n) : ∃ Q, Reach A Q ∧ Min Q := by
  have key : ∀ (k : Nat) (A : Display n), measure A ≤ k → ∃ Q, Reach A Q ∧ Min Q := by
    intro k
    induction k with
    | zero =>
      intro A hk
      exact ⟨A, Reach.refl A, fun Q' _ => by omega⟩
    | succ k ih =>
      intro A hk
      by_cases hmin : Min A
      · exact ⟨A, Reach.refl A, hmin⟩
      · rcases Classical.not_forall.mp hmin with ⟨Q', hQ'⟩
        have hr : Reach A Q' :=
          Classical.byContradiction fun hn => hQ' (fun h => absurd h hn)
        have hlt : measure Q' < measure A :=
          Nat.lt_of_not_le (fun hle => hQ' (fun _ => hle))
        rcases ih Q' (by omega) with ⟨Q, hQ, hQmin⟩
        exact ⟨Q, hr.trans hQ, hQmin⟩
  exact key (measure A) A (Nat.le_refl _)

/-- A position reached from a minimal one with the same measure is
    minimal. -/
theorem Min.of_reach {Q Q' : Display n} (hQ : Min Q) (h : Reach Q Q')
    (he : measure Q' = measure Q) : Min Q' := by
  intro Q'' h'
  rw [he]
  exact hQ Q'' (h.trans h')

/-! ### Counting -/

theorem filter_len_le {l : List Nat} {f g : Nat → Bool}
    (h : ∀ p, p ∈ l → f p = true → g p = true) :
    (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have iht := ih (fun p hp => h p (List.mem_cons_of_mem a hp))
    by_cases hf : f a = true
    · have hg := h a (List.mem_cons_self a t) hf
      rw [List.filter_cons_of_pos hf, List.filter_cons_of_pos hg]
      simp only [List.length_cons]
      omega
    · rw [List.filter_cons_of_neg hf]
      by_cases hg : g a = true
      · rw [List.filter_cons_of_pos hg]
        simp only [List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hg]
        exact iht

theorem filter_len_lt {l : List Nat} {f g : Nat → Bool}
    (h : ∀ p, p ∈ l → f p = true → g p = true)
    (hx : ∃ p, p ∈ l ∧ g p = true ∧ f p = false) :
    (l.filter f).length < (l.filter g).length := by
  induction l with
  | nil =>
    rcases hx with ⟨p, hp, _⟩
    exact absurd hp (List.not_mem_nil p)
  | cons a t ih =>
    have hle := filter_len_le (l := t) (fun p hp => h p (List.mem_cons_of_mem a hp))
    rcases hx with ⟨p, hp, hgp, hfp⟩
    rcases List.mem_cons.mp hp with hpa | hpt
    · rw [hpa] at hgp hfp
      rw [List.filter_cons_of_pos hgp,
        List.filter_cons_of_neg (by rw [hfp]; exact Bool.false_ne_true)]
      simp only [List.length_cons]
      omega
    · have iht := ih (fun p hp => h p (List.mem_cons_of_mem a hp)) ⟨p, hpt, hgp, hfp⟩
      by_cases hf : f a = true
      · have hg := h a (List.mem_cons_self a t) hf
        rw [List.filter_cons_of_pos hf, List.filter_cons_of_pos hg]
        simp only [List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hf]
        by_cases hg : g a = true
        · rw [List.filter_cons_of_pos hg]
          simp only [List.length_cons]
          omega
        · rw [List.filter_cons_of_neg hg]
          exact iht

theorem filter_len_succ {l : List Nat} (hnd : l.Nodup) {f g : Nat → Bool} {i : Nat}
    (hi : i ∈ l) (hfi : f i = false) (hgi : g i = true)
    (hfg : ∀ p, p ∈ l → p ≠ i → g p = f p) :
    (l.filter g).length = (l.filter f).length + 1 := by
  induction l with
  | nil => exact absurd hi (List.not_mem_nil i)
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hai : a = i
    · have hit : i ∉ t := by rw [← hai]; exact hnd'.1
      have hcongr : t.filter g = t.filter f :=
        List.filter_congr (fun p hp =>
          hfg p (List.mem_cons_of_mem a hp) (fun hpi => hit (hpi ▸ hp)))
      rw [hai, List.filter_cons_of_pos hgi,
        List.filter_cons_of_neg (by rw [hfi]; exact Bool.false_ne_true), hcongr]
      simp only [List.length_cons]
    · have hit : i ∈ t := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hai
        · exact h
      have iht := ih hnd'.2 hit (fun p hp hpi => hfg p (List.mem_cons_of_mem a hp) hpi)
      have hga : g a = f a := hfg a (List.mem_cons_self a t) hai
      by_cases hf : f a = true
      · rw [List.filter_cons_of_pos hf, List.filter_cons_of_pos (by rw [hga]; exact hf)]
        simp only [List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hf, List.filter_cons_of_neg (by rw [hga]; exact hf)]
        exact iht

theorem allIdx_nodup : (allIdx n).Nodup := by
  unfold allIdx
  exact List.nodup_range (n*n)

theorem measure_lt_of_black {A B : Display n} (h : count B .b < count A .b) :
    measure B < measure A := by
  unfold measure
  have h1 : (count B .b + 1) * (n*n + 1) ≤ count A .b * (n*n + 1) :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 := count_le B .w
  generalize count B .b * (n*n+1) = x at h1 ⊢
  generalize count A .b * (n*n+1) = y at h1 ⊢
  generalize n*n = N at h1 h2 ⊢
  omega

theorem measure_lt_of_white {A B : Display n} (hb : count B .b = count A .b)
    (hw : count B .w = count A .w + 1) : measure B < measure A := by
  unfold measure
  have h2 := count_le B .w
  rw [hb]
  generalize count A .b * (n*n+1) = y
  generalize n*n = N at h2 ⊢
  omega

/-! ### Reading one move

White plays on the empty point i of a position A. P is the display
with the stone placed. The black stones whose component has no liberty
on P are removed. Then the white component of i is removed if it has no
liberty. -/

theorem kind_oob {A : Display n} (hw : WFD A) {z : Nat} (hz : ¬ z < n*n) :
    kindAt A z = none :=
  SgoLife.kind_none_of_get (SgoLife.get_oob A hw z hz)

theorem kind_placed (A : Display n) (hw : WFD A) (i : Nat) (hi : i < n*n) (z : Nat) :
    kindAt (placedN n A .w i) z = if z = i then some .w else kindAt A z := by
  by_cases hz : z = i
  · rw [if_pos hz, hz]
    exact kindAt_placedN_self A .w i hw hi
  · rw [if_neg hz]
    exact kindAt_placedN_ne A .w i z hz

theorem move_exists (A : Display n) (i : Nat) (he : kindAt A i = none) :
    ∃ B, goMoveN n A .w i = some B := by
  have hocc : occD A i = false := SgoLife.occ_false_of_kind he
  unfold goMoveN
  rw [hocc]
  exact ⟨_, rfl⟩

theorem move_empty {A B : Display n} {i : Nat} (hm : goMoveN n A .w i = some B) :
    kindAt A i = none :=
  kindAt_none_of_empty A i (goMoveN_empty_at A .w i B hm)

theorem placed_wfd {A : Display n} (hw : WFD A) (i : Nat) : WFD (placedN n A .w i) := by
  have hs : A.cells.size = n*n := hw
  show (A.set i (some (DKind.w, 0))).cells.size = n*n
  rw [set_size]
  exact hs

/-- With nothing captured, the display after the captures reads as P. -/
theorem after_same {A : Display n} (hw : WFD A) {i : Nat}
    (hd : deadOppN n A .w i = []) :
    SameCells (afterCapN n A .w i) (placedN n A .w i) := by
  intro z
  by_cases hz : z < n*n
  · rw [kindAt_afterCapN A .w i z hz, hd]
    rfl
  · rw [kind_oob (SgoSwap.afterCapN_size A .w i) hz, kind_oob (placed_wfd hw i) hz]

theorem kind_erased (A : Display n) (i z : Nat) (hz : z < n*n) :
    kindAt (erasedN n A .w i) z =
      if (ownCompN n A .w i).contains z then none
      else kindAt (afterCapN n A .w i) z := by
  unfold kindAt
  rw [erasedN_get, if_pos hz]
  cases hd : (ownCompN n A .w i).contains z <;> simp

theorem count_congr {A B : Display n} (h : SameCells A B) (k : DKind) :
    count A k = count B k := by
  unfold count
  rw [List.filter_congr (fun p _ => by rw [h p])]

/-- Black stones are never added. -/
theorem move_black_sub {A B : Display n} (hA : Pos A) {i : Nat} (hi : i < n*n)
    (hm : goMoveN n A .w i = some B) (z : Nat) (h : kindAt B z = some .b) :
    kindAt A z = some .b := by
  rw [kindAt_standing A .w i B hm z (occD_of_kind h), kind_placed A hA.wfd i hi z] at h
  by_cases hz : z = i
  · rw [if_pos hz] at h
    exact absurd h (by decide)
  · rw [if_neg hz] at h
    exact h

theorem count_black_le {A B : Display n} (hA : Pos A) {i : Nat} (hi : i < n*n)
    (hm : goMoveN n A .w i = some B) : count B .b ≤ count A .b := by
  unfold count
  refine filter_len_le (fun p _ hp => ?_)
  rw [move_black_sub hA hi hm p (beq_iff_eq.mp hp)]
  rfl

/-- A move that captures leaves fewer black stones. -/
theorem move_capture {A B : Display n} (hA : Pos A) {i : Nat} (hi : i < n*n)
    (hm : goMoveN n A .w i = some B) (hd : deadOppN n A .w i ≠ []) :
    count B .b < count A .b := by
  have hemp : occD A i = false := goMoveN_empty_at A .w i B hm
  have hs : suicideN n A .w i = false := by
    cases hc : suicideN n A .w i
    · rfl
    · exact absurd (suicide_no_captures A .w i hA.wfd hi (by intro h; cases h)
        hA.legal hemp hc) hd
  have hB : B = afterCapN n A .w i := by
    rw [goMoveN_result A .w i B hm, hs]
    rfl
  -- a captured stone
  cases hl : deadOppN n A .w i with
  | nil => exact absurd hl hd
  | cons w tl =>
    have hw : w ∈ deadOppN n A .w i := by rw [hl]; exact List.mem_cons_self w tl
    rcases (mem_deadOppN_iff A .w i w).mp hw with ⟨hwb, hwk, _⟩
    have hwA : kindAt A w = some .b := by
      rw [kind_placed A hA.wfd i hi w] at hwk
      by_cases hwi : w = i
      · rw [if_pos hwi] at hwk
        exact absurd hwk (by decide)
      · rw [if_neg hwi] at hwk
        exact hwk
    have hwB : kindAt B w = none := by
      rw [hB, kindAt_afterCapN A .w i w (SgoLife.mem_allIdx.mp hwb),
        if_pos (List.contains_iff_mem.mpr hw)]
    unfold count
    refine filter_len_lt (fun p _ hp => ?_) ⟨w, hwb, ?_, ?_⟩
    · rw [move_black_sub hA hi hm p (beq_iff_eq.mp hp)]
      rfl
    · rw [hwA]
      rfl
    · rw [hwB]
      rfl

/-- A move that captures nothing and is no self-capture adds the stone. -/
theorem move_free {A B : Display n} (hA : Pos A) {i : Nat}
    (hm : goMoveN n A .w i = some B) (hd : deadOppN n A .w i = [])
    (hs : suicideN n A .w i = false) :
    SameCells B (placedN n A .w i) := by
  have hB : B = afterCapN n A .w i := by
    rw [goMoveN_result A .w i B hm, hs]
    rfl
  rw [hB]
  exact after_same hA.wfd hd

theorem count_placed {A : Display n} (hw : WFD A) {i : Nat} (hi : i < n*n)
    (he : kindAt A i = none) :
    count (placedN n A .w i) .b = count A .b ∧
    count (placedN n A .w i) .w = count A .w + 1 := by
  constructor
  · unfold count
    refine congrArg List.length (List.filter_congr (fun p _ => ?_))
    rw [kind_placed A hw i hi p]
    by_cases hp : p = i
    · rw [if_pos hp, hp, he]
      rfl
    · rw [if_neg hp]
  · unfold count
    refine filter_len_succ allIdx_nodup (SgoLife.mem_allIdx.mpr hi) ?_ ?_ ?_
    · rw [he]
      rfl
    · rw [kind_placed A hw i hi i, if_pos rfl]
      rfl
    · intro p _ hp
      rw [kind_placed A hw i hi p, if_neg hp]

/-- A self-capture: nothing is captured; the white component of the
    stone has no liberty on P; it is removed. -/
theorem move_self {A B : Display n} (hA : Pos A) {i : Nat} (hi : i < n*n)
    (hm : goMoveN n A .w i = some B) (hs : suicideN n A .w i = true) :
    deadOppN n A .w i = [] ∧
    noLibD (placedN n A .w i) (componentD (placedN n A .w i) i) = true ∧
    ∀ z, kindAt B z =
      if z ∈ componentD (placedN n A .w i) i then none else kindAt A z := by
  have hemp : occD A i = false := goMoveN_empty_at A .w i B hm
  have hd := suicide_no_captures A .w i hA.wfd hi (by intro h; cases h) hA.legal hemp hs
  have same := after_same hA.wfd (i := i) hd
  have hown : ownCompN n A .w i = componentD (placedN n A .w i) i := by
    unfold ownCompN
    exact SgoWit.componentD_samecells same i
  have hnl : noLibD (placedN n A .w i) (componentD (placedN n A .w i) i) = true := by
    have h1 : noLibD (afterCapN n A .w i) (ownCompN n A .w i) = true := hs
    rw [hown, SgoWit.noLibD_samecells same] at h1
    exact h1
  have hB : B = erasedN n A .w i := by
    rw [goMoveN_result A .w i B hm, hs]
    rfl
  have hPi : kindAt (placedN n A .w i) i = some .w := kindAt_placedN_self A .w i hA.wfd hi
  refine ⟨hd, hnl, fun z => ?_⟩
  by_cases hz : z < n*n
  · rw [hB, kind_erased A i z hz, hown]
    by_cases hmem : z ∈ componentD (placedN n A .w i) i
    · rw [if_pos (List.contains_iff_mem.mpr hmem), if_pos hmem]
    · rw [if_neg (fun hc => hmem (List.contains_iff_mem.mp hc)), if_neg hmem, same z,
        kind_placed A hA.wfd i hi z]
      have hzi : z ≠ i := fun h => hmem (h ▸ componentD_mem_self _ i .w hPi)
      rw [if_neg hzi]
  · have hnm : z ∉ componentD (placedN n A .w i) i := fun hmem =>
      hz (SgoLife.mem_allIdx.mp
        (componentD_board (SgoLife.mem_allIdx.mpr hi) hPi hmem))
    rw [if_neg hnm, kind_oob (goMoveN_wfd A .w i B hm) hz, kind_oob hA.wfd hz]

/-! ### The minimal position -/

/-- From a minimal position no move of White captures, and every move
    is a self-capture. -/
theorem Min.self {Q : Display n} (hQ : Min Q) (hP : Pos Q) {i : Nat} (hi : i < n*n)
    (he : kindAt Q i = none) :
    deadOppN n Q .w i = [] ∧
    noLibD (placedN n Q .w i) (componentD (placedN n Q .w i) i) = true := by
  rcases move_exists Q i he with ⟨B, hm⟩
  have hle : measure Q ≤ measure B := hQ B (Reach.step (Reach.refl Q) ⟨i, hi, hm⟩)
  have hd : deadOppN n Q .w i = [] := by
    cases hc : deadOppN n Q .w i with
    | nil => rfl
    | cons w tl =>
      have h1 := measure_lt_of_black (move_capture hP hi hm (by rw [hc]; simp))
      omega
  cases hs : suicideN n Q .w i
  · have same := move_free hP hm hd hs
    have hc := count_placed hP.wfd hi he
    have h1 := measure_lt_of_white (A := Q) (B := B)
      (by rw [count_congr same, hc.1]) (by rw [count_congr same, hc.2])
    omega
  · exact ⟨hd, (move_self hP hi hm hs).2.1⟩

/-- In a minimal position every neighbor of an empty point is a stone. -/
theorem Min.nb_occ {Q : Display n} (hQ : Min Q) (hP : Pos Q) {i q : Nat} (hi : i < n*n)
    (he : kindAt Q i = none) (hq : q ∈ allIdx n) (hadj : adjI n q i = true) :
    kindAt Q q ≠ none := by
  intro hqe
  have hnl := (hQ.self hP hi he).2
  have hqi : q ≠ i := by
    intro h
    rw [h, adjI_irrefl] at hadj
    exact Bool.noConfusion hadj
  have hocc : occD (placedN n Q .w i) q = false := by
    rw [occD_placedN_ne Q .w i q hqi]
    exact SgoLife.occ_false_of_kind hqe
  have hPi := kindAt_placedN_self Q .w i hP.wfd hi
  have h1 := (noLibD_eq_false_iff _ _).mpr
    ⟨q, hq, hocc, i, componentD_mem_self _ i .w hPi, hadj⟩
  rw [hnl] at h1
  exact Bool.noConfusion h1

/-- In a minimal position a white group next to an empty point has no
    other liberty. -/
theorem Min.only_lib {Q : Display n} (hQ : Min Q) (hP : Pos Q) {i w : Nat} (hi : i < n*n)
    (he : kindAt Q i = none) (hwb : w ∈ allIdx n) (hw : kindAt Q w = some .w)
    (hadj : adjI n w i = true) {e g : Nat} (heb : e ∈ allIdx n)
    (hg : g ∈ componentD Q w) (hge : adjI n e g = true) (hee : kindAt Q e = none) :
    e = i := by
  apply Classical.byContradiction
  intro hne
  have hnl := (hQ.self hP hi he).2
  have hPi := kindAt_placedN_self Q .w i hP.wfd hi
  have hag : ∀ z, z ∈ allIdx n → kindAt Q z = some .w →
      kindAt (placedN n Q .w i) z = some .w := by
    intro z _ hz
    have hzi : z ≠ i := by
      intro h
      rw [h, he] at hz
      exact absurd hz (by simp)
    rw [kindAt_placedN_ne Q .w i z hzi]
    exact hz
  have hiw : ConnK (placedN n Q .w i) .w i w :=
    ConnK.step ConnK.refl hwb (hag w hwb hw) hadj
  have hwg : ConnK (placedN n Q .w i) .w w g :=
    ConnK_transport Q _ .w hag ((componentD_mem_iff Q w .w hw g).mp hg)
  have hgi : g ∈ componentD (placedN n Q .w i) i :=
    (componentD_mem_iff _ i .w hPi g).mpr (ConnK_trans hiw hwg)
  have hocc : occD (placedN n Q .w i) e = false := by
    rw [occD_placedN_ne Q .w i e hne]
    exact SgoLife.occ_false_of_kind hee
  have h1 := (noLibD_eq_false_iff _ _).mpr ⟨e, heb, hocc, g, hgi, hge⟩
  rw [hnl] at h1
  exact Bool.noConfusion h1

/-! ### Roots and regions -/

theorem board_of_kind {A : Display n} (hw : WFD A) {z : Nat} {k : DKind}
    (h : kindAt A z = some k) : z ∈ allIdx n := by
  apply Classical.byContradiction
  intro hz
  rw [kind_oob hw (fun h' => hz (SgoLife.mem_allIdx.mpr h'))] at h
  exact absurd h (by simp)

/-- y is a liberty of the white group of w. -/
def IsRoot (Q : Display n) (w y : Nat) : Prop :=
  kindAt Q w = some .w ∧ y ∈ allIdx n ∧ kindAt Q y = none ∧
    ∃ g, g ∈ componentD Q w ∧ adjI n y g = true

theorem root_exists {Q : Display n} (hP : Pos Q) {w : Nat} (hw : kindAt Q w = some .w) :
    ∃ y, IsRoot Q w y := by
  rcases (noLibD_eq_false_iff Q _).mp (hP.legal w (occD_of_kind hw)) with
    ⟨q, hq, hocc, r, hr, hadj⟩
  exact ⟨q, hw, hq, kindAt_none_of_empty Q q hocc, r, hr, hadj⟩

/-- In a minimal position a white group has one liberty: its root. -/
theorem Min.root_unique {Q : Display n} (hQ : Min Q) (hP : Pos Q) {w y y' : Nat}
    (h : IsRoot Q w y) (h' : IsRoot Q w y') : y' = y := by
  rcases h with ⟨hw, hyb, hye, g, hg, hadj⟩
  rcases h' with ⟨_, hyb', hye', g', hg', hadj'⟩
  have hwb := board_of_kind hP.wfd hw
  have hgk := componentD_kind Q w .w hw g hg
  have hgb := componentD_board hwb hw hg
  have heq := componentD_eq_mem Q w g .w hwb hw hg
  exact hQ.only_lib hP (SgoLife.mem_allIdx.mp hyb) hye hgb hgk (adjI_symm hadj)
    hyb' ((heq g').mpr hg') hadj' hye'

open Classical in
/-- The label of a point on a minimal position: an empty point is its
    own root; a white stone has the root of its group; a black stone
    has none. The region of an empty point y is the set of the points
    with the label y + 1. -/
noncomputable def lab (Q : Display n) (e : Nat) : Nat :=
  if kindAt Q e = none then (if e < n*n then e + 1 else 0)
  else if h : ∃ y, IsRoot Q e y then Classical.choose h + 1 else 0

theorem lab_empty {Q : Display n} {e : Nat} (he : kindAt Q e = none) (hb : e < n*n) :
    lab Q e = e + 1 := by
  unfold lab
  rw [if_pos he, if_pos hb]

theorem lab_white {Q : Display n} (hQ : Min Q) (hP : Pos Q) {w y : Nat}
    (h : IsRoot Q w y) : lab Q w = y + 1 := by
  have hne : ¬ kindAt Q w = none := by
    rw [h.1]
    simp
  have hex : ∃ y, IsRoot Q w y := ⟨y, h⟩
  unfold lab
  rw [if_neg hne, dif_pos hex]
  rw [hQ.root_unique hP h (Classical.choose_spec hex)]

/-- A labelled point is an empty point of the board or a white stone
    with a root. -/
theorem lab_cases {Q : Display n} {e : Nat} (h : lab Q e ≠ 0) :
    (kindAt Q e = none ∧ e < n*n) ∨ (∃ y, IsRoot Q e y) := by
  unfold lab at h
  by_cases he : kindAt Q e = none
  · rw [if_pos he] at h
    by_cases hb : e < n*n
    · exact Or.inl ⟨he, hb⟩
    · rw [if_neg hb] at h
      exact absurd rfl h
  · rw [if_neg he] at h
    by_cases hex : ∃ y, IsRoot Q e y
    · exact Or.inr hex
    · rw [dif_neg hex] at h
      exact absurd rfl h

/-! ### The swap

In a minimal position let x be a white stone and y its root. White can
reach the position with the same stones except that y is white and x is
empty. He plays y: the region of y empties. Then he plays the points of
the region other than x, in any order. -/

/-- With nothing captured, the move is a self-capture exactly when the
    white component of the stone has no liberty on P. -/
theorem suicide_eq {A : Display n} (hw : WFD A) {i : Nat}
    (hd : deadOppN n A .w i = []) :
    suicideN n A .w i =
      noLibD (placedN n A .w i) (componentD (placedN n A .w i) i) := by
  have same := after_same hw (i := i) hd
  unfold suicideN ownCompN
  rw [SgoWit.componentD_samecells same i, SgoWit.noLibD_samecells same]

/-- The move of White on an empty point of a minimal position: the
    white component of the stone on P is removed, and nothing else
    changes. -/
theorem Min.move {Q : Display n} (hQ : Min Q) (hP : Pos Q) {i : Nat} (hi : i < n*n)
    (he : kindAt Q i = none) :
    ∃ B, goMoveN n Q .w i = some B ∧ ∀ z, kindAt B z =
      if z ∈ componentD (placedN n Q .w i) i then none else kindAt Q z := by
  rcases move_exists Q i he with ⟨B, hm⟩
  have h := hQ.self hP hi he
  have hs : suicideN n Q .w i = true := by
    rw [suicide_eq hP.wfd h.1]
    exact h.2
  exact ⟨B, hm, (move_self hP hi hm hs).2.2⟩

/-- Walking on P from a white stone t: on the display PE, where every
    white stone of P is white or gone, one stays among the white stones
    connected to t, or one meets an empty point next to them. -/
theorem walk_fill {P PE : Display n}
    (hk : ∀ q, q ∈ allIdx n → kindAt P q = some .w →
      kindAt PE q = some .w ∨ kindAt PE q = none)
    {t q : Nat} (hc : ConnK P .w t q) :
    ConnK PE .w t q ∨
    ∃ g e, ConnK PE .w t g ∧ e ∈ allIdx n ∧ kindAt PE e = none ∧ adjI n e g = true := by
  induction hc with
  | refl => exact Or.inl ConnK.refl
  | step _ hqi hqk hadj ih =>
    rcases ih with ih | ih
    · rcases hk _ hqi hqk with hw | hn
      · exact Or.inl (ConnK.step ih hqi hw hadj)
      · exact Or.inr ⟨_, _, ih, hqi, hn, hadj⟩
    · exact Or.inr ih

/-- The displays met while the region of y is refilled: reached from Q;
    outside the region they read as Q; inside, a point is empty or
    white; x is empty. -/
structure Fill (Q : Display n) (y x : Nat) (E : Display n) : Prop where
  reach : Reach Q E
  pos : Pos E
  out : ∀ z, z ∉ componentD (placedN n Q .w y) y → kindAt E z = kindAt Q z
  inn : ∀ z, z ∈ componentD (placedN n Q .w y) y →
    kindAt E z = none ∨ kindAt E z = some .w
  hole : kindAt E x = none

/-- The region of the root y of x: y itself and white stones of Q; it
    holds x. -/
theorem region_facts {Q : Display n} (hP : Pos Q) {x y : Nat} (hroot : IsRoot Q x y) :
    kindAt (placedN n Q .w y) y = some .w ∧
    y ∈ componentD (placedN n Q .w y) y ∧
    (∀ z, z ∈ componentD (placedN n Q .w y) y → z ∈ allIdx n) ∧
    (∀ z, z ∈ componentD (placedN n Q .w y) y → z ≠ y → kindAt Q z = some .w) ∧
    x ∈ componentD (placedN n Q .w y) y ∧ x ≠ y := by
  rcases hroot with ⟨hx, hyb, hye, g, hg, hadj⟩
  have hyl := SgoLife.mem_allIdx.mp hyb
  have hPy := kindAt_placedN_self Q .w y hP.wfd hyl
  have hxb := board_of_kind hP.wfd hx
  have hxy : x ≠ y := by
    intro h
    rw [h, hye] at hx
    exact absurd hx (by simp)
  have hag : ∀ z, z ∈ allIdx n → kindAt Q z = some .w →
      kindAt (placedN n Q .w y) z = some .w := by
    intro z _ hz
    have hzy : z ≠ y := by
      intro h
      rw [h, hye] at hz
      exact absurd hz (by simp)
    rw [kindAt_placedN_ne Q .w y z hzy]
    exact hz
  have hgk := componentD_kind Q x .w hx g hg
  have hgb := componentD_board hxb hx hg
  have hyg : ConnK (placedN n Q .w y) .w y g :=
    ConnK.step ConnK.refl hgb (hag g hgb hgk) (adjI_symm hadj)
  have hgx : ConnK (placedN n Q .w y) .w g x :=
    ConnK_transport Q _ .w hag
      (ConnK_symm hxb hx ((componentD_mem_iff Q x .w hx g).mp hg))
  refine ⟨hPy, componentD_mem_self _ y .w hPy, fun z hz => componentD_board hyb hPy hz,
    ?_, (componentD_mem_iff _ y .w hPy x).mpr (ConnK_trans hyg hgx), hxy⟩
  intro z hz hzy
  have h1 := componentD_kind _ y .w hPy z hz
  rw [kindAt_placedN_ne Q .w y z hzy] at h1
  exact h1

/-- One stone of the refill. -/
theorem Fill.step {Q E : Display n} (hQ : Min Q) (hP : Pos Q) {x y : Nat}
    (hroot : IsRoot Q x y) (hE : Fill Q y x E) {t : Nat}
    (ht : t ∈ componentD (placedN n Q .w y) y) (htx : t ≠ x)
    (hte : kindAt E t = none) :
    ∃ E', Fill Q y x E' ∧
      ∀ z, kindAt E' z = if z = t then some .w else kindAt E z := by
  obtain ⟨hPy, hRy, hRb, hRw, hRx, hxy⟩ := region_facts hP hroot
  have hye : kindAt Q y = none := hroot.2.2.1
  have hyb : y ∈ allIdx n := hroot.2.1
  have hi : t < n*n := SgoLife.mem_allIdx.mp (hRb t ht)
  rcases move_exists E t hte with ⟨B, hm⟩
  have hreach : Reach Q B := Reach.step hE.reach ⟨t, hi, hm⟩
  -- the black stones of E are those of Q
  have hblack : ∀ z, (kindAt E z == some DKind.b) = (kindAt Q z == some DKind.b) := by
    intro z
    by_cases hz : z ∈ componentD (placedN n Q .w y) y
    · have hQz : (kindAt Q z == some DKind.b) = false := by
        by_cases hzy : z = y
        · rw [hzy, hye]; rfl
        · rw [hRw z hz hzy]; rfl
      rw [hQz]
      rcases hE.inn z hz with h | h <;> rw [h] <;> rfl
    · rw [hE.out z hz]
  have hcount : count E .b = count Q .b := by
    unfold count
    exact congrArg List.length (List.filter_congr (fun p _ => hblack p))
  -- nothing is captured: Q is minimal
  have hd : deadOppN n E .w t = [] := by
    cases hc : deadOppN n E .w t with
    | nil => rfl
    | cons w tl =>
      have h1 := move_capture hE.pos hi hm (by rw [hc]; simp)
      rw [hcount] at h1
      have h2 := measure_lt_of_black h1
      have h3 := hQ B hreach
      omega
  -- the stone has a liberty: walk on P from t to x
  have hPEt : kindAt (placedN n E .w t) t = some .w :=
    kindAt_placedN_self E .w t hE.pos.wfd hi
  have hkPE : ∀ q, kindAt (placedN n E .w t) q = if q = t then some .w else kindAt E q :=
    kind_placed E hE.pos.wfd t hi
  have hk : ∀ q, q ∈ allIdx n → kindAt (placedN n Q .w y) q = some .w →
      kindAt (placedN n E .w t) q = some .w ∨ kindAt (placedN n E .w t) q = none := by
    intro q _ hq
    rw [hkPE q]
    by_cases hqt : q = t
    · rw [if_pos hqt]
      exact Or.inl rfl
    · rw [if_neg hqt]
      by_cases hqR : q ∈ componentD (placedN n Q .w y) y
      · rcases hE.inn q hqR with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rw [hE.out q hqR]
        have hqy : q ≠ y := fun h => hqR (h ▸ hRy)
        rw [kindAt_placedN_ne Q .w y q hqy] at hq
        exact Or.inl hq
  have hyt : ConnK (placedN n Q .w y) .w y t := (componentD_mem_iff _ y .w hPy t).mp ht
  have hyx : ConnK (placedN n Q .w y) .w y x := (componentD_mem_iff _ y .w hPy x).mp hRx
  have htx' : ConnK (placedN n Q .w y) .w t x := ConnK_trans (ConnK_symm hyb hPy hyt) hyx
  have hxPE : kindAt (placedN n E .w t) x = none := by
    rw [hkPE x, if_neg (fun h => htx h.symm)]
    exact hE.hole
  have hlib : noLibD (placedN n E .w t) (componentD (placedN n E .w t) t) = false := by
    rcases walk_fill hk htx' with hc | ⟨g, e, hc, heb, hee, hadj⟩
    · have h1 := ConnK_kind hPEt hc
      rw [hxPE] at h1
      exact absurd h1 (by simp)
    · exact (noLibD_eq_false_iff _ _).mpr
        ⟨e, heb, SgoLife.occ_false_of_kind hee, g,
          (componentD_mem_iff _ t .w hPEt g).mpr hc, hadj⟩
  have hs : suicideN n E .w t = false := by
    rw [suicide_eq hE.pos.wfd hd]
    exact hlib
  have same := move_free hE.pos hm hd hs
  have hkB : ∀ z, kindAt B z = if z = t then some .w else kindAt E z := by
    intro z
    rw [same z, hkPE z]
  refine ⟨B, ⟨hreach, Step.pos ⟨t, hi, hm⟩ hE.pos, ?_, ?_, ?_⟩, hkB⟩
  · intro z hz
    have hzt : z ≠ t := fun h => hz (h ▸ ht)
    rw [hkB z, if_neg hzt]
    exact hE.out z hz
  · intro z hz
    rw [hkB z]
    by_cases hzt : z = t
    · rw [if_pos hzt]
      exact Or.inr rfl
    · rw [if_neg hzt]
      exact hE.inn z hz
  · rw [hkB x, if_neg (fun h => htx h.symm)]
    exact hE.hole

/-- A list of stones of the refill. -/
theorem Fill.list {Q : Display n} (hQ : Min Q) (hP : Pos Q) {x y : Nat}
    (hroot : IsRoot Q x y) (ts : List Nat) :
    ∀ (E : Display n), Fill Q y x E → ts.Nodup →
    (∀ t, t ∈ ts → t ∈ componentD (placedN n Q .w y) y ∧ t ≠ x ∧ kindAt E t = none) →
    ∃ E', Fill Q y x E' ∧
      ∀ z, kindAt E' z = if z ∈ ts then some .w else kindAt E z := by
  induction ts with
  | nil =>
    intro E hE _ _
    exact ⟨E, hE, fun z => by rw [if_neg (List.not_mem_nil z)]⟩
  | cons t ts ih =>
    intro E hE hnd hts
    have hnd' := List.nodup_cons.mp hnd
    have ht := hts t (List.mem_cons_self t ts)
    rcases Fill.step hQ hP hroot hE ht.1 ht.2.1 ht.2.2 with ⟨E1, hE1, hk1⟩
    have hts1 : ∀ t', t' ∈ ts →
        t' ∈ componentD (placedN n Q .w y) y ∧ t' ≠ x ∧ kindAt E1 t' = none := by
      intro t' ht'
      have h := hts t' (List.mem_cons_of_mem t ht')
      have hne : t' ≠ t := fun hh => hnd'.1 (hh ▸ ht')
      exact ⟨h.1, h.2.1, by rw [hk1 t', if_neg hne]; exact h.2.2⟩
    rcases ih E1 hE1 hnd'.2 hts1 with ⟨E', hE', hk'⟩
    refine ⟨E', hE', fun z => ?_⟩
    rw [hk' z]
    by_cases hz : z ∈ ts
    · rw [if_pos hz, if_pos (List.mem_cons_of_mem t hz)]
    · rw [if_neg hz, hk1 z]
      by_cases hzt : z = t
      · rw [if_pos hzt, if_pos (hzt ▸ List.mem_cons_self t ts)]
      · rw [if_neg hzt, if_neg (fun h => by
          rcases List.mem_cons.mp h with h | h
          · exact hzt h
          · exact hz h)]

/-- The points of the region of y other than x. -/
def others (Q : Display n) (y x : Nat) : List Nat :=
  (allIdx n).filter fun z => (componentD (placedN n Q .w y) y).contains z && z != x

theorem mem_others {Q : Display n} {y x t : Nat} :
    t ∈ others Q y x ↔
      t ∈ allIdx n ∧ t ∈ componentD (placedN n Q .w y) y ∧ t ≠ x := by
  unfold others
  rw [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne]

theorem others_nodup (Q : Display n) (y x : Nat) : (others Q y x).Nodup :=
  List.Nodup.sublist (List.filter_sublist _) allIdx_nodup

/-- **The swap.** In a minimal position let y be the root of the white
    stone x. White can reach a minimal position with the same stones,
    except that y is white and x is empty. -/
theorem Min.swap {Q : Display n} (hQ : Min Q) (hP : Pos Q) {x y : Nat}
    (hroot : IsRoot Q x y) :
    ∃ Q', Reach Q Q' ∧ Min Q' ∧ Pos Q' ∧
      ∀ z, kindAt Q' z =
        if z = y then some .w else if z = x then none else kindAt Q z := by
  obtain ⟨_, hRy, hRb, hRw, hRx, hxy⟩ := region_facts hP hroot
  have hx : kindAt Q x = some .w := hroot.1
  have hyb : y ∈ allIdx n := hroot.2.1
  have hye : kindAt Q y = none := hroot.2.2.1
  have hyl := SgoLife.mem_allIdx.mp hyb
  -- White plays y: the region empties
  rcases hQ.move hP hyl hye with ⟨B1, hm1, hk1⟩
  have hF1 : Fill Q y x B1 := by
    refine ⟨Reach.step (Reach.refl Q) ⟨y, hyl, hm1⟩, Step.pos ⟨y, hyl, hm1⟩ hP, ?_, ?_, ?_⟩
    · intro z hz
      rw [hk1 z, if_neg hz]
    · intro z hz
      rw [hk1 z, if_pos hz]
      exact Or.inl rfl
    · rw [hk1 x, if_pos hRx]
  -- then the points of the region other than x
  rcases Fill.list hQ hP hroot (others Q y x) B1 hF1 (others_nodup Q y x) (fun t ht => by
      have h := mem_others.mp ht
      exact ⟨h.2.1, h.2.2, by rw [hk1 t, if_pos h.2.1]⟩) with ⟨Q', hF', hk'⟩
  have hkQ' : ∀ z, kindAt Q' z =
      if z = y then some .w else if z = x then none else kindAt Q z := by
    intro z
    rw [hk' z]
    by_cases hz : z ∈ others Q y x
    · have h := mem_others.mp hz
      rw [if_pos hz]
      by_cases hzy : z = y
      · rw [if_pos hzy]
      · rw [if_neg hzy, if_neg h.2.2, hRw z h.2.1 hzy]
    · rw [if_neg hz, hk1 z]
      by_cases hzR : z ∈ componentD (placedN n Q .w y) y
      · have hzx : z = x := Classical.byContradiction (fun hne =>
          hz (mem_others.mpr ⟨hRb z hzR, hzR, hne⟩))
        rw [if_pos hzR, hzx, if_neg hxy, if_pos rfl]
      · have hzy : z ≠ y := fun h => hzR (h ▸ hRy)
        have hzx : z ≠ x := fun h => hzR (h ▸ hRx)
        rw [if_neg hzR, if_neg hzy, if_neg hzx]
  -- the counts are those of Q
  have hb : count Q' .b = count Q .b := by
    unfold count
    refine congrArg List.length (List.filter_congr (fun p _ => ?_))
    rw [hkQ' p]
    by_cases hpy : p = y
    · rw [if_pos hpy, hpy, hye]
      rfl
    · rw [if_neg hpy]
      by_cases hpx : p = x
      · rw [if_pos hpx, hpx, hx]
        rfl
      · rw [if_neg hpx]
  have hw : count Q' .w = count Q .w := by
    have h1 : count Q .w =
        ((allIdx n).filter fun z => kindAt Q z == some DKind.w && z != x).length + 1 := by
      unfold count
      refine filter_len_succ allIdx_nodup (board_of_kind hP.wfd hx) ?_ ?_ ?_
      · simp
      · rw [hx]
        rfl
      · intro p _ hpx
        have h : (p != x) = true := bne_iff_ne.mpr hpx
        rw [h, Bool.and_true]
    have h2 : count Q' .w =
        ((allIdx n).filter fun z => kindAt Q z == some DKind.w && z != x).length + 1 := by
      unfold count
      refine filter_len_succ allIdx_nodup hyb ?_ ?_ ?_
      · rw [hye]
        rfl
      · rw [hkQ' y, if_pos rfl]
        rfl
      · intro p _ hpy
        rw [hkQ' p, if_neg hpy]
        by_cases hpx : p = x
        · rw [if_pos hpx, hpx]
          simp
        · rw [if_neg hpx]
          have h : (p != x) = true := bne_iff_ne.mpr hpx
          rw [h, Bool.and_true]
    rw [h1, h2]
  have hme : measure Q' = measure Q := by
    unfold measure
    rw [hb, hw]
  exact ⟨Q', hF'.reach, hQ.of_reach hF'.reach hme, hF'.pos, hkQ'⟩

/-! ### Two thin liberties -/

/-- y is a liberty of the black group of p. -/
def isLib (Q : Display n) (p y : Nat) : Bool :=
  !occD Q y && (componentD Q p).any fun g => adjI n y g

theorem isLib_iff {Q : Display n} {p y : Nat} :
    isLib Q p y = true ↔
      kindAt Q y = none ∧ ∃ g, g ∈ componentD Q p ∧ adjI n y g = true := by
  unfold isLib
  rw [Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨h1, g, hg, hadj⟩
    have ho : occD Q y = false := by
      cases hc : occD Q y
      · rfl
      · rw [hc] at h1
        simp at h1
    exact ⟨kindAt_none_of_empty Q y ho, g, hg, hadj⟩
  · rintro ⟨h1, g, hg, hadj⟩
    exact ⟨by rw [SgoLife.occ_false_of_kind h1]; rfl, g, hg, hadj⟩

/-- The number of liberties of the black group of p. -/
def nlib (Q : Display n) (p : Nat) : Nat := ((allIdx n).filter (isLib Q p)).length

/-- y is a thin liberty of the black group of p: an empty point, every
    point of whose region is next to the group. -/
def Thin (Q : Display n) (p y : Nat) : Prop :=
  y ∈ allIdx n ∧ kindAt Q y = none ∧
    ∀ e, lab Q e = y + 1 → ∃ g, g ∈ componentD Q p ∧ adjI n e g = true

theorem conn_keep_w {X X' : Display n} {i : Nat} (hk : kindAt X i = some .w)
    (hb : ∀ q, q ∈ componentD X i → kindAt X' q = some .w) {q : Nat}
    (hc : ConnK X .w i q) : ConnK X' .w i q := by
  induction hc with
  | refl => exact ConnK.refl
  | step hc' hqi hqk hadj ih =>
    exact ConnK.step ih hqi
      (hb _ ((componentD_mem_iff X i .w hk _).mpr (ConnK.step hc' hqi hqk hadj))) hadj

/-- In a minimal position: the black group of p has two thin
    liberties; or White can reach a minimal position in which it has a
    liberty less, and whose thin liberties are thin liberties here. -/
theorem Min.thin_step {Q : Display n} (hQ : Min Q) (hP : Pos Q) {p : Nat}
    (hp : kindAt Q p = some .b) :
    (∃ y1 y2, y1 ≠ y2 ∧ Thin Q p y1 ∧ Thin Q p y2) ∨
    (∃ Q' : Display n, Min Q' ∧ Pos Q' ∧ kindAt Q' p = some .b ∧
      nlib Q' p < nlib Q p ∧ ∀ y, Thin Q' p y → Thin Q p y) := by
  have hpb := board_of_kind hP.wfd hp
  by_cases hall : ∀ y, y ∈ allIdx n → isLib Q p y = true → Thin Q p y
  · left
    rcases (noLibD_eq_false_iff Q _).mp (hP.legal p (occD_of_kind hp)) with
      ⟨y1, hy1b, hocc1, r1, hr1, hadj1⟩
    have hy1e := kindAt_none_of_empty Q y1 hocc1
    have hl1 : isLib Q p y1 = true := isLib_iff.mpr ⟨hy1e, r1, hr1, hadj1⟩
    by_cases h2 : ∃ y2, y2 ∈ allIdx n ∧ isLib Q p y2 = true ∧ y2 ≠ y1
    · rcases h2 with ⟨y2, hy2b, hl2, hne⟩
      exact ⟨y1, y2, fun h => hne h.symm, hall y1 hy1b hl1, hall y2 hy2b hl2⟩
    · -- the only liberty: White plays it and captures
      exfalso
      have hy1l := SgoLife.mem_allIdx.mp hy1b
      have hd := (hQ.self hP hy1l hy1e).1
      have hkP : ∀ z, kindAt (placedN n Q .w y1) z = some .b ↔ kindAt Q z = some .b := by
        intro z
        rw [kind_placed Q hP.wfd y1 hy1l z]
        by_cases hz : z = y1
        · rw [if_pos hz, hz, hy1e]
          constructor <;> intro h <;> exact absurd h (by decide)
        · rw [if_neg hz]
      have hpP : kindAt (placedN n Q .w y1) p = some .b := (hkP p).mpr hp
      have hmem : p ∈ deadOppN n Q .w y1 := by
        refine (mem_deadOppN_iff Q .w y1 p).mpr ⟨hpb, hpP, ?_⟩
        cases hc : noLibD (placedN n Q .w y1) (componentD (placedN n Q .w y1) p)
        · exfalso
          rcases (noLibD_eq_false_iff _ _).mp hc with ⟨q, hq, hocc, r, hr, hadj⟩
          have hqy : q ≠ y1 := by
            intro h
            rw [h, occD_of_kind (kindAt_placedN_self Q .w y1 hP.wfd hy1l)] at hocc
            exact Bool.noConfusion hocc
          rw [occD_placedN_ne Q .w y1 q hqy] at hocc
          have hrQ : r ∈ componentD Q p :=
            (componentD_transport (placedN n Q .w y1) Q .b (fun z _ => hkP z) p hpP hp r).mp hr
          exact h2 ⟨q, hq, isLib_iff.mpr ⟨kindAt_none_of_empty Q q hocc, r, hrQ, hadj⟩, hqy⟩
        · rfl
      rw [hd] at hmem
      exact absurd hmem (List.not_mem_nil p)
  · right
    rcases Classical.not_forall.mp hall with ⟨y, hy⟩
    have hyb : y ∈ allIdx n := Classical.byContradiction fun hn => hy (fun h => absurd h hn)
    have hl : isLib Q p y = true :=
      Classical.byContradiction fun hn => hy (fun _ h => absurd h hn)
    have hnt : ¬ Thin Q p y := fun ht => hy (fun _ _ => ht)
    rcases isLib_iff.mp hl with ⟨hye, g0, hg0, hadj0⟩
    -- a point of the region of y that is not next to the group
    have hex : ∃ x, lab Q x = y + 1 ∧ ¬ ∃ g, g ∈ componentD Q p ∧ adjI n x g = true := by
      apply Classical.byContradiction
      intro hno
      exact hnt ⟨hyb, hye, fun e he => Classical.byContradiction fun hn => hno ⟨e, he, hn⟩⟩
    rcases hex with ⟨x, hlx, hxn⟩
    have hxy : x ≠ y := fun h => hxn ⟨g0, hg0, h ▸ hadj0⟩
    have hroot : IsRoot Q x y := by
      rcases lab_cases (Q := Q) (e := x) (by rw [hlx]; exact Nat.succ_ne_zero y) with
        ⟨hxe, hxl⟩ | ⟨y', hr⟩
      · rw [lab_empty hxe hxl] at hlx
        exact absurd (Nat.succ.inj hlx) hxy
      · rw [lab_white hQ hP hr] at hlx
        rw [← Nat.succ.inj hlx]
        exact hr
    rcases hQ.swap hP hroot with ⟨Q', _, hQ', hP', hk'⟩
    have hx : kindAt Q x = some .w := hroot.1
    have hkb : ∀ z, kindAt Q' z = some .b ↔ kindAt Q z = some .b := by
      intro z
      rw [hk' z]
      by_cases hzy : z = y
      · rw [if_pos hzy, hzy, hye]
        constructor <;> intro h <;> exact absurd h (by decide)
      · rw [if_neg hzy]
        by_cases hzx : z = x
        · rw [if_pos hzx, hzx, hx]
          constructor <;> intro h <;> exact absurd h (by decide)
        · rw [if_neg hzx]
    have hp' : kindAt Q' p = some .b := (hkb p).mpr hp
    have hcomp : ∀ q, q ∈ componentD Q' p ↔ q ∈ componentD Q p :=
      componentD_transport Q' Q .b (fun z _ => hkb z) p hp' hp
    have hyw : kindAt Q' y = some .w := by rw [hk' y, if_pos rfl]
    have hsame : ∀ z, z ≠ y → z ≠ x → kindAt Q' z = kindAt Q z :=
      fun z h1 h2 => by rw [hk' z, if_neg h1, if_neg h2]
    refine ⟨Q', hQ', hP', hp', ?_, ?_⟩
    · -- one liberty less
      unfold nlib
      refine filter_len_lt (fun z _ hz => ?_) ⟨y, hyb, hl, ?_⟩
      · rcases isLib_iff.mp hz with ⟨hze, g, hg, hadj⟩
        have hzy : z ≠ y := by
          intro h
          rw [h, hyw] at hze
          exact absurd hze (by simp)
        have hzx : z ≠ x := fun h => hxn ⟨g, (hcomp g).mp hg, h ▸ hadj⟩
        exact isLib_iff.mpr ⟨by rw [← hsame z hzy hzx]; exact hze, g, (hcomp g).mp hg, hadj⟩
      · cases hc : isLib Q' p y
        · rfl
        · rw [(isLib_iff.mp hc).1] at hyw
          exact absurd hyw (by simp)
    · -- a thin liberty of Q' is a thin liberty of Q
      intro y1 ht
      rcases ht with ⟨hy1b, hy1e, hcov⟩
      have hy1l := SgoLife.mem_allIdx.mp hy1b
      have hy1y : y1 ≠ y := by
        intro h
        rw [h, hyw] at hy1e
        exact absurd hy1e (by simp)
      have hy1x : y1 ≠ x := by
        intro h
        rcases hcov y1 (lab_empty hy1e hy1l) with ⟨g, hg, hadj⟩
        exact hxn ⟨g, (hcomp g).mp hg, h ▸ hadj⟩
      have hy1Q : kindAt Q y1 = none := by
        rw [← hsame y1 hy1y hy1x]
        exact hy1e
      refine ⟨hy1b, hy1Q, fun e he => ?_⟩
      have hl' : lab Q' e = y1 + 1 := by
        rcases lab_cases (Q := Q) (e := e) (by rw [he]; exact Nat.succ_ne_zero y1) with
          ⟨hee, hel⟩ | ⟨y'', hr⟩
        · rw [lab_empty hee hel] at he
          have hey : e = y1 := Nat.succ.inj he
          rw [hey]
          exact lab_empty hy1e hy1l
        · rw [lab_white hQ hP hr] at he
          have hyy : y'' = y1 := Nat.succ.inj he
          rw [hyy] at hr
          have hew := hr.1
          have heb := board_of_kind hP.wfd hew
          -- the group of e does not hold x: its root is y1, not y
          have hkeep : ∀ q, q ∈ componentD Q e → kindAt Q' q = some .w := by
            intro q hq
            have hqw := componentD_kind Q e .w hew q hq
            have hqy : q ≠ y := by
              intro h
              rw [h, hye] at hqw
              exact absurd hqw (by simp)
            have hqx : q ≠ x := by
              intro h
              rw [h] at hq
              have heq := componentD_eq_mem Q e x .w heb hew hq
              rcases hr with ⟨_, hb1, he1, g, hg, hadj⟩
              have hrx : IsRoot Q x y1 := ⟨hx, hb1, he1, g, (heq g).mpr hg, hadj⟩
              exact hy1y (hQ.root_unique hP hroot hrx)
            rw [hsame q hqy hqx]
            exact hqw
          rcases hr with ⟨_, _, _, g, hg, hadj⟩
          have hew' : kindAt Q' e = some .w := hkeep e (componentD_mem_self Q e .w hew)
          have hg' : g ∈ componentD Q' e :=
            (componentD_mem_iff Q' e .w hew' g).mpr
              (conn_keep_w hew hkeep ((componentD_mem_iff Q e .w hew g).mp hg))
          exact lab_white hQ' hP' ⟨hew', hy1b, hy1e, g, hg', hadj⟩
      rcases hcov e hl' with ⟨g, hg, hadj⟩
      exact ⟨g, (hcomp g).mp hg, hadj⟩

theorem Min.two_thin_aux : ∀ (k : Nat) (Q : Display n), Min Q → Pos Q → ∀ p,
    kindAt Q p = some .b → nlib Q p ≤ k →
    ∃ y1 y2, y1 ≠ y2 ∧ Thin Q p y1 ∧ Thin Q p y2 := by
  intro k
  induction k with
  | zero =>
    intro Q hQ hP p hp hk
    rcases hQ.thin_step hP hp with h | ⟨Q', _, _, _, hlt, _⟩
    · exact h
    · omega
  | succ k ih =>
    intro Q hQ hP p hp hk
    rcases hQ.thin_step hP hp with h | ⟨Q', hQ', hP', hp', hlt, htr⟩
    · exact h
    · rcases ih Q' hQ' hP' p hp' (by omega) with ⟨y1, y2, hne, h1, h2⟩
      exact ⟨y1, y2, hne, htr y1 h1, htr y2 h2⟩

/-- **In a minimal position every black group has two thin liberties.** -/
theorem Min.two_thin {Q : Display n} (hQ : Min Q) (hP : Pos Q) {p : Nat}
    (hp : kindAt Q p = some .b) :
    ∃ y1 y2, y1 ≠ y2 ∧ Thin Q p y1 ∧ Thin Q p y2 :=
  Min.two_thin_aux (nlib Q p) Q hQ hP p hp (Nat.le_refl _)

/-! ### A minimal position is alive -/

/-- **A minimal position is alive.** Its black stones, with the regions
    as holes, satisfy the conditions of SgoLife. -/
theorem Min.alive {Q : Display n} (hQ : Min Q) (hP : Pos Q) :
    SgoLife.Alive Q (fun p => kindAt Q p == some .b) (lab Q) := by
  have hF : ∀ {i : Nat}, (kindAt Q i == some DKind.b) = true → kindAt Q i = some .b :=
    fun h => beq_iff_eq.mp h
  have hcl : ∀ i, kindAt Q i ≠ some .r := hP.classical
  -- a neighbor of a labelled point is black or has the same label
  have hnb : ∀ e q, lab Q e ≠ 0 → q ∈ allIdx n → adjI n q e = true →
      (kindAt Q q == some DKind.b) = true ∨ lab Q q = lab Q e := by
    intro e q he hq hadj
    cases hkq : kindAt Q q with
    | none =>
      right
      have hql := SgoLife.mem_allIdx.mp hq
      rcases lab_cases he with ⟨hee, hel⟩ | ⟨y, hr⟩
      · exact absurd hkq (hQ.nb_occ hP hel hee hq hadj)
      · have hew := hr.1
        have hrq : IsRoot Q e q := ⟨hew, hq, hkq, e, componentD_mem_self Q e .w hew, hadj⟩
        rw [lab_white hQ hP hr, lab_empty hkq hql, hQ.root_unique hP hr hrq]
    | some k =>
      cases k with
      | b =>
        left
        rfl
      | r => exact absurd hkq (hcl q)
      | w =>
        right
        rcases lab_cases he with ⟨hee, hel⟩ | ⟨y, hr⟩
        · have heb := SgoLife.mem_allIdx.mpr hel
          have hrq : IsRoot Q q e :=
            ⟨hkq, heb, hee, q, componentD_mem_self Q q .w hkq, adjI_symm hadj⟩
          rw [lab_white hQ hP hrq, lab_empty hee hel]
        · have hew := hr.1
          have heb := board_of_kind hP.wfd hew
          have hqe : q ∈ componentD Q e :=
            componentD_maximal Q e .w hew q hq hkq e (componentD_mem_self Q e .w hew) hadj
          have heq := componentD_eq_mem Q e q .w heb hew hqe
          rcases hr with ⟨_, hyb, hye, g, hg, hadj'⟩
          have hrq : IsRoot Q q y := ⟨hkq, hyb, hye, g, (heq g).mpr hg, hadj'⟩
          rw [lab_white hQ hP hrq, lab_white hQ hP ⟨hew, hyb, hye, g, hg, hadj'⟩]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    exact board_of_kind hP.wfd (hF hi)
  · intro i hi
    exact Or.inl (hF hi)
  · intro i j _ hk _ _ _
    exact absurd hk (hcl i)
  · intro i j _ hk _ _ _
    exact absurd hk (hcl i)
  · intro e he
    rcases lab_cases he with ⟨_, hel⟩ | ⟨y, hr⟩
    · exact SgoLife.mem_allIdx.mpr hel
    · exact board_of_kind hP.wfd hr.1
  · intro e he
    show (kindAt Q e == some DKind.b) = false
    rcases lab_cases he with ⟨hee, _⟩ | ⟨y, hr⟩
    · rw [hee]
      rfl
    · rw [hr.1]
      rfl
  · intro e q he hq hadj
    exact hnb e q he hq hadj
  · intro i _ hk
    rcases hQ.two_thin hP hk with ⟨y1, y2, hne, h1, h2⟩
    exact ⟨y1 + 1, y2 + 1, Nat.succ_ne_zero y1, Nat.succ_ne_zero y2,
      fun h => hne (Nat.succ.inj h),
      ⟨y1, lab_empty h1.2.1 (SgoLife.mem_allIdx.mp h1.1)⟩,
      ⟨y2, lab_empty h2.2.1 (SgoLife.mem_allIdx.mp h2.1)⟩, h1.2.2, h2.2.2⟩
  · intro i _ hk
    exact absurd hk (hcl i)
  · intro e he
    rcases lab_cases he with ⟨hee, _⟩ | ⟨y, hr⟩
    · exact Or.inl hee
    · exact Or.inr hr.1
  · intro e he
    rcases lab_cases he with ⟨hee, _⟩ | ⟨y, hr⟩
    · exact ⟨e, rfl, hee⟩
    · exact ⟨y, by rw [lab_white hQ hP hr,
        lab_empty hr.2.2.1 (SgoLife.mem_allIdx.mp hr.2.1)], hr.2.2.1⟩

/-! ### Back to the first position -/

theorem Reach.black_sub {A Q : Display n} (h : Reach A Q) (hA : Pos A) :
    ∀ z, kindAt Q z = some .b → kindAt A z = some .b := by
  induction h with
  | refl => exact fun _ hz => hz
  | step h' hs ih =>
    intro z hz
    rcases hs with ⟨i, hi, hm⟩
    exact ih z (move_black_sub (h'.pos hA) hi hm z hz)

/-- A captured black stone is gone after the move. -/
theorem move_dead_gone {A B : Display n} (hA : Pos A) {i : Nat} (hi : i < n*n)
    (hm : goMoveN n A .w i = some B) {w : Nat} (hw : w ∈ deadOppN n A .w i) :
    kindAt B w = none := by
  have hemp : occD A i = false := goMoveN_empty_at A .w i B hm
  have hs : suicideN n A .w i = false := by
    cases hc : suicideN n A .w i
    · rfl
    · have hd := suicide_no_captures A .w i hA.wfd hi (by intro h; cases h)
        hA.legal hemp hc
      rw [hd] at hw
      exact absurd hw (List.not_mem_nil w)
  have hB : B = afterCapN n A .w i := by
    rw [goMoveN_result A .w i B hm, hs]
    rfl
  rcases (mem_deadOppN_iff A .w i w).mp hw with ⟨hwb, _, _⟩
  rw [hB, kindAt_afterCapN A .w i w (SgoLife.mem_allIdx.mp hwb),
    if_pos (List.contains_iff_mem.mpr hw)]

/-- A black stone that is not captured stays. -/
theorem move_black_keep {A B : Display n} (hA : Pos A) {i : Nat} (hi : i < n*n)
    (hm : goMoveN n A .w i = some B) {e : Nat} (he : kindAt A e = some .b)
    (hnd : e ∉ deadOppN n A .w i) : kindAt B e = some .b := by
  have heb := SgoLife.mem_allIdx.mp (board_of_kind hA.wfd he)
  have hei : e ≠ i := by
    intro h
    rw [h, move_empty hm] at he
    exact absurd he (by simp)
  have hC : kindAt (afterCapN n A .w i) e = some .b := by
    rw [kindAt_afterCapN A .w i e heb,
      if_neg (fun hc => hnd (List.contains_iff_mem.mp hc)),
      kindAt_placedN_ne A .w i e hei]
    exact he
  rw [goMoveN_result A .w i B hm]
  by_cases hs : suicideN n A .w i = true
  · rw [if_pos hs, kind_erased A i e heb]
    have hno : ¬ (ownCompN n A .w i).contains e = true := by
      intro hc
      have h1 := componentD_kind (afterCapN n A .w i) i .w
        (kindAt_afterCapN_self A .w i hA.wfd hi (by intro h; cases h)) e
        (List.contains_iff_mem.mp hc)
      rw [hC] at h1
      exact absurd h1 (by decide)
    rw [if_neg hno]
    exact hC
  · rw [if_neg hs]
    exact hC

/-- A black stone next to a black stone that survives the move survives
    it too: groups are captured whole. -/
theorem move_black_adj {A B : Display n} (hA : Pos A) {i : Nat} (hi : i < n*n)
    (hm : goMoveN n A .w i = some B) {s e : Nat} (hs : kindAt B s = some .b)
    (he : kindAt A e = some .b) (hadj : adjI n e s = true) :
    kindAt B e = some .b := by
  refine move_black_keep hA hi hm he (fun hd => ?_)
  have hsA := move_black_sub hA hi hm s hs
  have hem := move_empty hm
  have hne : ∀ z, kindAt A z = some .b → z ≠ i := by
    intro z hz h
    rw [h, hem] at hz
    exact absurd hz (by simp)
  have hPe : kindAt (placedN n A .w i) e = some .b := by
    rw [kindAt_placedN_ne A .w i e (hne e he)]
    exact he
  have hPs : kindAt (placedN n A .w i) s = some .b := by
    rw [kindAt_placedN_ne A .w i s (hne s hsA)]
    exact hsA
  have hse : s ∈ componentD (placedN n A .w i) e :=
    componentD_maximal _ e .b hPe s (board_of_kind hA.wfd hsA) hPs e
      (componentD_mem_self _ e .b hPe) (adjI_symm hadj)
  have h1 := move_dead_gone hA hi hm (deadOppN_component_closed A .w i e s hd hse)
  rw [hs] at h1
  exact absurd h1 (by simp)

theorem Reach.black_adj {A Q : Display n} (h : Reach A Q) (hA : Pos A) :
    ∀ s e, kindAt Q s = some .b → kindAt A e = some .b → adjI n e s = true →
      kindAt Q e = some .b := by
  induction h with
  | refl => exact fun _ _ _ he _ => he
  | step h' hs ih =>
    intro s e hsk he hadj
    rcases hs with ⟨i, hi, hm⟩
    have hB := h'.pos hA
    exact move_black_adj hB hi hm hsk
      (ih s e (move_black_sub hB hi hm s hsk) he hadj) hadj

open Classical in
/-- The labels kept on the first position A: those of the regions of Q
    that hold no black stone of A. -/
noncomputable def labA (A Q : Display n) (e : Nat) : Nat :=
  if ∃ e', lab Q e' = lab Q e ∧ kindAt A e' = some .b then 0 else lab Q e

theorem labA_eq {A Q : Display n} {e : Nat}
    (h : ∀ e', lab Q e' = lab Q e → kindAt A e' ≠ some .b) :
    labA A Q e = lab Q e := by
  unfold labA
  rw [if_neg (fun ⟨e', h1, h2⟩ => h e' h1 h2)]

theorem labA_ne {A Q : Display n} {e : Nat} (h : labA A Q e ≠ 0) :
    (∀ e', lab Q e' = lab Q e → kindAt A e' ≠ some .b) ∧ labA A Q e = lab Q e := by
  unfold labA at h ⊢
  by_cases hc : ∃ e', lab Q e' = lab Q e ∧ kindAt A e' = some .b
  · rw [if_pos hc] at h
    exact absurd rfl h
  · rw [if_neg hc]
    exact ⟨fun e' h1 h2 => hc ⟨e', h1, h2⟩, rfl⟩

/-- **The converse.** From a position A, White alone can reach a
    position Q whose black stones form an alive set of A. So every black
    stone of A lies in an alive set or is captured by White alone, and
    he captures all the others together. -/
theorem converse {A : Display n} (hA : Pos A) :
    ∃ Q, Reach A Q ∧
      SgoLife.Alive A (fun p => kindAt Q p == some .b) (labA A Q) := by
  rcases exists_min A with ⟨Q, hreach, hQ⟩
  have hP := hreach.pos hA
  have hal := hQ.alive hP
  have hsub := hreach.black_sub hA
  have hadjB := hreach.black_adj hA
  have hcl : ∀ i, kindAt A i ≠ some .r := hA.classical
  have hF : ∀ {i : Nat}, (kindAt Q i == some DKind.b) = true → kindAt Q i = some .b :=
    fun h => beq_iff_eq.mp h
  -- the groups only grow from Q back to A
  have hcomp : ∀ i, kindAt Q i = some .b → ∀ g, g ∈ componentD Q i →
      g ∈ componentD A i := by
    intro i hi g hg
    exact (componentD_mem_iff A i .b (hsub i hi) g).mpr
      (ConnK_transport Q A .b (fun z _ hz => hsub z hz)
        ((componentD_mem_iff Q i .b hi g).mp hg))
  -- a thin region holds no black stone of A
  have hclean : ∀ i y, kindAt Q i = some .b → Thin Q i y →
      ∀ e', lab Q e' = y + 1 → kindAt A e' ≠ some .b := by
    intro i y hi ht e' he' hb
    rcases ht.2.2 e' he' with ⟨g, hg, hadj⟩
    have hgQ := componentD_kind Q i .b hi g hg
    have h1 := hadjB g e' hgQ hb hadj
    rcases hal.kinds e' (by rw [he']; exact Nat.succ_ne_zero y) with h2 | h2
    · rw [h2] at h1
      exact absurd h1 (by simp)
    · rw [h2] at h1
      exact absurd h1 (by decide)
  refine ⟨Q, hreach, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hal.pre.board
  · intro i hi
    exact Or.inl (hsub i (hF hi))
  · intro i j _ hk _ _ _
    exact absurd hk (hcl i)
  · intro i j _ hk _ _ _
    exact absurd hk (hcl i)
  · intro e he
    exact hal.pre.holeB e (by rw [← (labA_ne he).2]; exact he)
  · intro e he
    exact hal.pre.holeOut e (by rw [← (labA_ne he).2]; exact he)
  · intro e q he hq hadj
    have hne := labA_ne he
    have he' : lab Q e ≠ 0 := by
      rw [← hne.2]
      exact he
    rcases hal.pre.holeNb e q he' hq hadj with h | h
    · exact Or.inl h
    · right
      rw [hne.2, labA_eq (A := A) (Q := Q) (e := q)
        (fun e' h1 => hne.1 e' (h1.trans h)), h]
  · intro i hi _
    have hiQ := hF hi
    rcases hQ.two_thin hP hiQ with ⟨y1, y2, hne, h1, h2⟩
    have key : ∀ y, Thin Q i y → (∃ e, labA A Q e = y + 1) ∧
        ∀ e, labA A Q e = y + 1 → ∃ p, p ∈ componentD A i ∧ adjI n e p = true := by
      intro y ht
      have hly : lab Q y = y + 1 := lab_empty ht.2.1 (SgoLife.mem_allIdx.mp ht.1)
      refine ⟨⟨y, ?_⟩, ?_⟩
      · rw [labA_eq (A := A) (Q := Q) (e := y)
          (fun e' h1 => hclean i y hiQ ht e' (h1.trans hly)), hly]
      · intro e he
        have hne' := labA_ne (A := A) (Q := Q) (e := e)
          (by rw [he]; exact Nat.succ_ne_zero y)
        rcases ht.2.2 e (by rw [← hne'.2]; exact he) with ⟨g, hg, hadj⟩
        exact ⟨g, hcomp i hiQ g hg, hadj⟩
    exact ⟨y1 + 1, y2 + 1, Nat.succ_ne_zero y1, Nat.succ_ne_zero y2,
      fun h => hne (Nat.succ.inj h),
      (key y1 h1).1, (key y2 h2).1, (key y1 h1).2, (key y2 h2).2⟩
  · intro i _ hk
    exact absurd hk (hcl i)
  · intro e he
    have hne := labA_ne he
    cases hk : kindAt A e with
    | none => exact Or.inl rfl
    | some k =>
      cases k with
      | w => exact Or.inr rfl
      | b => exact absurd hk (hne.1 e rfl)
      | r => exact absurd hk (hcl e)
  · -- a kept region has an empty point on A: A is legal
    intro e he
    have hne := labA_ne he
    have he' : lab Q e ≠ 0 := by
      rw [← hne.2]
      exact he
    apply Classical.byContradiction
    intro hno
    have hw : ∀ z, lab Q z = lab Q e → kindAt A z = some .w := by
      intro z hz
      cases hk : kindAt A z with
      | none =>
        exfalso
        exact hno ⟨z, by rw [labA_eq (A := A) (Q := Q) (e := z)
          (fun e' h1 => hne.1 e' (h1.trans hz)), hz, hne.2], hk⟩
      | some k =>
        cases k with
        | w => rfl
        | b => exact absurd hk (hne.1 z hz)
        | r => exact absurd hk (hcl z)
    have hew := hw e rfl
    have hin : ∀ q, ConnK A .w e q → lab Q q = lab Q e := by
      intro q hc
      induction hc with
      | refl => rfl
      | step _ hqi hqk hadj ih =>
        rcases hal.pre.holeNb _ _ (by rw [ih]; exact he') hqi hadj with h | h
        · have h1 := hsub _ (hF h)
          rw [hqk] at h1
          exact absurd h1 (by decide)
        · exact h.trans ih
    rcases (noLibD_eq_false_iff A _).mp (hA.legal e (occD_of_kind hew)) with
      ⟨q0, hq0, hocc, r0, hr0, hadj0⟩
    have hr0l := hin r0 ((componentD_mem_iff A e .w hew r0).mp hr0)
    have hq0e := kindAt_none_of_empty A q0 hocc
    rcases hal.pre.holeNb r0 q0 (by rw [hr0l]; exact he') hq0 hadj0 with h | h
    · have h1 := hsub q0 (hF h)
      rw [hq0e] at h1
      exact absurd h1 (by simp)
    · have h1 := hw q0 (h.trans hr0l)
      rw [hq0e] at h1
      exact absurd h1 (by simp)

/-- Every black stone of a position lies in an alive set, or White
    alone reaches a position in which it is no longer a black stone. -/
theorem safe_or_captured {A : Display n} (hA : Pos A) (p : Nat) :
    (∃ F H, SgoLife.Alive A F H ∧ F p = true) ∨
    (∃ Q, Reach A Q ∧ kindAt Q p ≠ some .b) := by
  rcases converse hA with ⟨Q, hr, hal⟩
  by_cases hp : kindAt Q p = some .b
  · refine Or.inl ⟨_, _, hal, ?_⟩
    show (kindAt Q p == some DKind.b) = true
    rw [hp]
    rfl
  · exact Or.inr ⟨Q, hr, hp⟩

/-! ### On the display calculus

A classical run of White is a run of turns of SGo in which Black
passes (`onestage_right`): the stones are the same. -/

/-- White's classical moves in order. -/
def soloRun : Display n → List Nat → Option (Display n)
  | A, [] => some A
  | A, i :: is => (goMoveN n A .w i).bind fun B => soloRun B is

theorem soloRun_append (A : Display n) (is : List Nat) (i : Nat) :
    soloRun A (is ++ [i]) = (soloRun A is).bind fun B => goMoveN n B .w i := by
  induction is generalizing A with
  | nil =>
    show (goMoveN n A .w i).bind (fun B => soloRun B []) = goMoveN n A .w i
    cases h : goMoveN n A .w i <;> rfl
  | cons j js ih =>
    show (goMoveN n A .w j).bind (fun B => soloRun B (js ++ [i]))
      = ((goMoveN n A .w j).bind fun B => soloRun B js).bind fun B => goMoveN n B .w i
    cases h : goMoveN n A .w j with
    | none => rfl
    | some B => exact ih B

theorem Reach.run {A Q : Display n} (h : Reach A Q) :
    ∃ is : List Nat, (∀ i, i ∈ is → i < n*n) ∧ soloRun A is = some Q := by
  induction h with
  | refl => exact ⟨[], fun _ h => absurd h (List.not_mem_nil _), rfl⟩
  | step _ hs ih =>
    rcases ih with ⟨is, hb, hrun⟩
    rcases hs with ⟨i, hi, hm⟩
    refine ⟨is ++ [i], ?_, ?_⟩
    · intro j hj
      rcases List.mem_append.mp hj with h | h
      · exact hb j h
      · rw [List.mem_singleton.mp h]
        exact hi
    · rw [soloRun_append, hrun]
      exact hm

/-- A classical run of White, played as turns of SGo with Black
    passing: every move is on an empty intersection, and the stones at
    the end are the same. -/
theorem run_sgo : ∀ (is : List Nat) (A Q D : Display n) (t : Nat), Pos A → WFD D →
    SameCells D A → StampsBelow D t → 1 ≤ t → (∀ i, i ∈ is → i < n*n) →
    soloRun A is = some Q →
    SgoLife.LegalRun D t (is.map some) ∧
    SameCells (SgoLife.whiteRun D t (is.map some)) Q := by
  intro is
  induction is with
  | nil =>
    intro A Q D t _ _ hc _ _ _ hrun
    have hQ : A = Q := Option.some.inj hrun
    rw [← hQ]
    exact ⟨trivial, hc⟩
  | cons i is ih =>
    intro A Q D t hA hw hc hst ht hb hrun
    have hi := hb i (List.mem_cons_self i is)
    cases hm : goMoveN n A .w i with
    | none =>
      have h0 : soloRun A (i :: is) = none := by
        show (goMoveN n A .w i).bind _ = none
        rw [hm]
        rfl
      rw [h0] at hrun
      exact absurd hrun (by simp)
    | some B =>
      have hrunB : soloRun B is = some Q := by
        have h0 : soloRun A (i :: is) = soloRun B is := by
          show (goMoveN n A .w i).bind _ = _
          rw [hm]
          rfl
        rw [← h0]
        exact hrun
      have h1 := onestage_right t ht A D i hA.wfd hw hi hA.classical hA.legal hc hst B hm
      have h2 := ih B Q (resolveTurn D t none (some i)) (t+1) (Step.pos ⟨i, hi, hm⟩ hA)
        (resolveTurn_wfd D t none (some i) hw) h1
        (resolveTurn_stampsBelow D t none (some i) hst) (Nat.succ_le_succ (Nat.zero_le t))
        (fun j hj => hb j (List.mem_cons_of_mem i hj)) hrunB
      refine ⟨⟨?_, h2.1⟩, h2.2⟩
      intro j hj
      have hij : i = j := Option.some.inj hj
      rw [← hij]
      exact ⟨SgoLife.mem_allIdx.mpr hi, by rw [hc i]; exact move_empty hm⟩

/-- **The converse, on the display calculus.** Let D be a display
    without q-stones in which every component has a liberty, with its
    stamps below t, t ≥ 1. There are moves of White, each on an empty
    intersection, after which, Black passing, the black stones left form
    an alive set of D. -/
theorem converse_sgo {D : Display n} (hD : Pos D) {t : Nat} (ht : 1 ≤ t)
    (hst : StampsBelow D t) :
    ∃ (is : List Nat) (H : Nat → Nat), SgoLife.LegalRun D t (is.map some) ∧
      SgoLife.Alive D
        (fun p => kindAt (SgoLife.whiteRun D t (is.map some)) p == some .b) H := by
  rcases converse hD with ⟨Q, hreach, hal⟩
  rcases hreach.run with ⟨is, hb, hrun⟩
  have h := run_sgo is D Q D t hD hD.wfd (fun _ => rfl) hst ht hb hrun
  refine ⟨is, labA D Q, h.1, ?_⟩
  have hfun : (fun p => kindAt (SgoLife.whiteRun D t (is.map some)) p == some DKind.b)
      = (fun p => kindAt Q p == some DKind.b) := funext (fun p => by rw [h.2 p])
  rw [hfun]
  exact hal

/-- **Safe is alive.** In a position, a black stone lies in an alive set
    exactly when White alone, Black passing, never captures it. -/
theorem safe_iff_alive {D : Display n} (hD : Pos D) {t : Nat} (ht : 1 ≤ t)
    (hst : StampsBelow D t) (p : Nat) (hp : kindAt D p = some .b) :
    (∃ F H, SgoLife.Alive D F H ∧ F p = true) ↔
    (∀ ms : List (Option Nat), SgoLife.LegalRun D t ms →
      kindAt (SgoLife.whiteRun D t ms) p = some .b) := by
  constructor
  · rintro ⟨F, H, hal, hF⟩ ms hL
    exact (SgoLife.alive_white_run ms D t hD.wfd ht hal hL).2 p hF hp
  · intro hsafe
    rcases converse_sgo hD ht hst with ⟨is, H, hL, hal⟩
    exact ⟨_, H, hal, by
      show (kindAt (SgoLife.whiteRun D t (is.map some)) p == some DKind.b) = true
      rw [hsafe _ hL]
      rfl⟩

/-- The color-swapped display of a position is a position. -/
theorem Pos.swap {D : Display n} (hD : Pos D) : Pos (swapD D) := by
  refine ⟨swapD_wfd hD.wfd, ?_, ?_⟩
  · intro i hi
    rw [kindAt_swapD] at hi
    cases hk : kindAt D i with
    | none =>
      rw [hk] at hi
      exact absurd hi (by simp)
    | some k =>
      rw [hk] at hi
      cases k with
      | b => exact absurd hi (by decide)
      | w => exact absurd hi (by decide)
      | r => exact hD.classical i hk
  · intro i hi
    rw [occD_swapD] at hi
    rw [componentD_swapD, noLibD_swapD]
    exact hD.legal i hi

/-- **Safe is alive, for White.** The same for a white stone, read on
    the color-swapped display: there Black's run is White's
    (`resolveTurn_swapD`), and a set alive for White is an alive set. -/
theorem safe_iff_alive_white {D : Display n} (hD : Pos D) {t : Nat} (ht : 1 ≤ t)
    (hst : StampsBelow D t) (p : Nat) (hp : kindAt D p = some .w) :
    (∃ F H, SgoLife.Alive (swapD D) F H ∧ F p = true) ↔
    (∀ ms : List (Option Nat), SgoLife.LegalRun (swapD D) t ms →
      kindAt (SgoLife.whiteRun (swapD D) t ms) p = some .b) :=
  safe_iff_alive hD.swap ht (fun i => by rw [stampAt_swapD]; exact hst i) p
    (SgoLife.kind_swap_b.mpr hp)

end SgoSolo
