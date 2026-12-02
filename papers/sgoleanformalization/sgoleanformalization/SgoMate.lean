/- SgoMate.lean — checkmate never robs the defender.

   The count of a checkmate (the app's draft rule). Let White be the
   attacker and A an alive set of his. The points outside A fall into
   regions. A region is *open* when Black can fill it with black stones
   but for some interior points left empty (his eyes), the rest of the
   board as it is, so that a stone of the region lies in an alive set.
   An open region goes to Black whole; any other region to White.

   `noRob`: let P be the position after Black moved alone for as long
   as he liked (A is still alive there and its stones are white), and
   let a black stone p of P lie in an alive set. Then the region of p
   is open on the position D of the count. So a stone Black keeps is in
   an open region: the count never gives White a point Black would own.
   `noRob_run`: the same for P reached from D by a run of Black alone.
   `noRob_safe`: the same for a black stone that White alone, Black
   passing, never captures from P (by `SgoSolo.safe_iff_alive`).

   The witness. E is the set of the points of the region that lie in a
   hole of Black's alive set used by one of its groups; everything else
   in the region becomes black. The groups of the alive set grow into
   the filled region and keep their holes.

   The key lemma (`nest`): a stone of A never lies in such a hole. If it
   did, its group, inside the hole, has two holes of its own; each holds
   an empty point next to it, so in Black's hole, so next to Black's
   group; that puts Black's group inside each of White's two holes, and
   they are one.

   Not here: displays with q-stones (the converse of life is false
   there), and the count of empty points (an empty point Black owns is
   next to a stone of his, so it lies in the region of that stone).
-/
import SgoSolo

open SgoGo SgoDisplay SgoInv SgoSwap SgoLife

namespace SgoMate

variable {n : Nat}

/-- The region of p outside A: the points joined to p by a path of
    board points outside A. -/
inductive Reg (n : Nat) (A : Nat → Bool) (p : Nat) : Nat → Prop where
  | refl : p ∈ allIdx n → A p = false → Reg n A p p
  | step {x q : Nat} : Reg n A p x → q ∈ allIdx n → A q = false →
      adjI n q x = true → Reg n A p q

theorem Reg.board {A : Nat → Bool} {p q : Nat} (h : Reg n A p q) : q ∈ allIdx n := by
  cases h with
  | refl hb _ => exact hb
  | step _ hb _ _ => exact hb

/-- Every neighbor of q on the board is in the region. -/
def Interior (n : Nat) (A : Nat → Bool) (p q : Nat) : Prop :=
  ∀ r, r ∈ allIdx n → adjI n r q = true → Reg n A p r

/-- The display with black stones on B and nothing on Z (Z first). -/
def fillD (D : Display n) (B Z : Nat → Bool) : Display n :=
  ⟨(Array.range (n*n)).map fun q =>
    if Z q then none else if B q then some (DKind.b, 0) else D.get q⟩

theorem kind_fill (D : Display n) (hw : WFD D) (B Z : Nat → Bool)
    (hB : ∀ q, B q = true → q ∈ allIdx n) (q : Nat) :
    kindAt (fillD D B Z) q =
      if Z q = true then none else if B q = true then some .b else kindAt D q := by
  unfold kindAt fillD
  rw [get_map_range]
  by_cases hq : q < n*n
  · rw [if_pos hq]
    by_cases hZ : Z q = true
    · rw [if_pos hZ, if_pos hZ]
      rfl
    · rw [if_neg hZ, if_neg hZ]
      by_cases hb : B q = true
      · rw [if_pos hb, if_pos hb]
        rfl
      · rw [if_neg hb, if_neg hb]
  · rw [if_neg hq]
    have hb : ¬ B q = true := fun h => hq (mem_allIdx.mp (hB q h))
    rw [if_neg hb, SgoLife.get_oob D hw q hq]
    split <;> rfl

/-- The region of p is open on D: fill it with black stones but for
    some interior points left empty, and p lies in an alive set. -/
def Open (D : Display n) (A : Nat → Bool) (p : Nat) : Prop :=
  ∃ B Z : Nat → Bool, (∀ q, B q = true ↔ Reg n A p q) ∧
    (∀ q, Z q = true → B q = true ∧ Interior n A p q) ∧
    ∃ F' H', Alive (fillD D B Z) F' H' ∧ F' p = true

/-! ### The setting: Black's alive set F on P, White's alive set A on P -/

section
variable {P : Display n} {A : Nat → Bool} {HA : Nat → Nat}
  {F : Nat → Bool} {H : Nat → Nat}

theorem F_occ (hF : Alive P F H) {q : Nat} (h : F q = true) : kindAt P q ≠ none := by
  intro hn
  rcases hF.pre.stone q h with h1 | h1 <;> rw [hn] at h1 <;> exact absurd h1 (by simp)

theorem F_black (hcP : IsClassical P) (hF : Alive P F H) {q : Nat} (h : F q = true) :
    kindAt P q = some .b := by
  rcases hF.pre.stone q h with h1 | h1
  · exact h1
  · exact absurd h1 (hcP q)

theorem A_false_of_kind (hAw : ∀ i, A i = true → kindAt P i = some .w) {q : Nat}
    (h : kindAt P q ≠ some .w) : A q = false := by
  cases hq : A q with
  | false => rfl
  | true => exact absurd (hAw q hq) h

theorem hole_zero_of_black (hF : Alive P F H) {q : Nat} (hq : kindAt P q = some .b) :
    H q = 0 := by
  cases Nat.eq_zero_or_pos (H q) with
  | inl h => exact h
  | inr h =>
    rcases hF.kinds q (Nat.pos_iff_ne_zero.mp h) with h1 | h1 <;> rw [hq] at h1 <;>
      exact absurd h1 (by simp)

theorem hole_zero_of_F (hF : Alive P F H) {q : Nat} (h : F q = true) : H q = 0 := by
  cases Nat.eq_zero_or_pos (H q) with
  | inl h0 => exact h0
  | inr h0 =>
    have := hF.pre.holeOut q (Nat.pos_iff_ne_zero.mp h0)
    rw [h] at this
    exact absurd this (by simp)

/-- In a hole of F, the white component of a white stone stays in the hole. -/
theorem comp_in_hole (hF : Alive P F H) {w : Nat}
    {a : Nat} (ha : a ≠ 0) (hw : H w = a) :
    ∀ m, ConnK P .w w m → H m = a := by
  intro m hm
  induction hm with
  | refl => exact hw
  | step _ hqi hqk hadj ih =>
    rcases hF.pre.holeNb _ _ (by rw [ih]; exact ha) hqi hadj with h | h
    · rcases hF.pre.stone _ h with h1 | h1 <;> rw [hqk] at h1 <;> exact absurd h1 (by simp)
    · rw [h, ih]

/-- In a hole of A (on the swapped display), a black component of P stays in the hole. -/
theorem comp_in_holeA (hA : Alive (swapD P) A HA) {d : Nat}
    {b : Nat} (hb : b ≠ 0) (hd : HA d = b) :
    ∀ m, ConnK P .b d m → HA m = b := by
  intro m hm
  induction hm with
  | refl => exact hd
  | step _ hqi hqk hadj ih =>
    rcases hA.pre.holeNb _ _ (by rw [ih]; exact hb) hqi hadj with h | h
    · rcases hA.pre.stone _ h with h1 | h1 <;> rw [kindAt_swapD, hqk] at h1 <;>
        exact absurd h1 (by decide)
    · rw [h, ih]

/-- A good hole: a hole of F every point of which is next to the component
    of a black stone of F. -/
def Good (P : Display n) (F : Nat → Bool) (H : Nat → Nat) (a : Nat) : Prop :=
  a ≠ 0 ∧ ∃ i, F i = true ∧ kindAt P i = some .b ∧
    ∀ e, H e = a → ∃ c, c ∈ componentD P i ∧ adjI n e c = true

/-- **The key lemma.** A stone of A never lies in a good hole of F. -/
theorem nest (hA : Alive (swapD P) A HA) (hF : Alive P F H)
    (hAw : ∀ i, A i = true → kindAt P i = some .w)
    {a : Nat} (hg : Good P F H a) {w : Nat} (hw : H w = a) : A w = false := by
  rcases hg with ⟨ha, i, hFi, hib, hadjI⟩
  cases hAw' : A w with
  | false => rfl
  | true =>
    exfalso
    have hwk : kindAt P w = some .w := hAw w hAw'
    have hwb : kindAt (swapD P) w = some .b := kind_swap_b.mpr hwk
    have hib' : i ∈ allIdx n := hF.pre.board i hFi
    rcases hA.pre.bholes w hAw' hwb with ⟨b1, b2, hb1, hb2, h12, ⟨e1, he1⟩, ⟨e2, he2⟩, c1, c2⟩
    -- each hole of A has an empty point; it lies in Black's hole a, so it is next to
    -- Black's component, which then lies in that hole of A
    have key : ∀ b, b ≠ 0 → (∃ e, HA e = b) →
        (∀ e, HA e = b → ∃ p, p ∈ componentD (swapD P) w ∧ adjI n e p = true) →
        ∀ m, m ∈ componentD P i → HA m = b := by
      intro b hb ⟨e0, he0⟩ cb
      rcases hA.room e0 (by rw [he0]; exact hb) with ⟨e, he, hemp⟩
      rw [he0] at he
      have hempP : kindAt P e = none := by
        rw [kindAt_swapD] at hemp
        cases h : kindAt P e with
        | none => rfl
        | some k => rw [h] at hemp; exact absurd hemp (by simp)
      rcases cb e he with ⟨c, hc, hadj⟩
      have hcP : c ∈ componentD P w := by
        rw [componentD_swapD] at hc
        exact hc
      have hcw : ConnK P .w w c := (componentD_mem_iff P w .w hwk c).mp hcP
      have hHc : H c = a := comp_in_hole hF ha hw c hcw
      have heb : e ∈ allIdx n := hA.pre.holeB e (by rw [he]; exact hb)
      have hHe : H e = a := by
        rcases hF.pre.holeNb c e (by rw [hHc]; exact ha) heb hadj with h | h
        · exact absurd hempP (F_occ hF h)
        · rw [h, hHc]
      rcases hadjI e hHe with ⟨d, hd, hdadj⟩
      have hdk : kindAt P d = some .b := componentD_kind P i .b hib d hd
      have hdb : d ∈ allIdx n := ConnK_board hib' ((componentD_mem_iff P i .b hib d).mp hd)
      have hHd : HA d = b := by
        rcases hA.pre.holeNb e d (by rw [he]; exact hb) hdb (adjI_symm hdadj) with h | h
        · rcases hA.pre.stone d h with h1 | h1 <;> rw [kindAt_swapD, hdk] at h1 <;>
            exact absurd h1 (by decide)
        · rw [h, he]
      intro m hm
      have hdm : ConnK P .b d m := ConnK_trans
        (ConnK_symm hib' hib ((componentD_mem_iff P i .b hib d).mp hd))
        ((componentD_mem_iff P i .b hib m).mp hm)
      exact comp_in_holeA hA hb hHd m hdm
    have k1 := key b1 hb1 ⟨e1, he1⟩ c1 i (componentD_mem_self P i .b hib)
    have k2 := key b2 hb2 ⟨e2, he2⟩ c2 i (componentD_mem_self P i .b hib)
    exact h12 (k1.symm.trans k2)

end

/-! ### The theorem -/

open Classical in
/-- **Checkmate never robs the defender.** D: the position of the count;
    P: the position after Black moved alone, without q-stones. A, alive
    for White on P, is white there; F is alive for Black on P. A stone p of F lies in an open region of D. -/
theorem noRob {D P : Display n} (hwD : WFD D) (hcP : IsClassical P)
    {A : Nat → Bool} {HA : Nat → Nat} (hA : Alive (swapD P) A HA)
    (hAw : ∀ i, A i = true → kindAt P i = some .w)
    {F : Nat → Bool} {H : Nat → Nat} (hF : Alive P F H)
    {p : Nat} (hp : F p = true) : Open D A p := by
  -- the region, the good holes in it, the fill
  let Rp : Nat → Prop := fun q => Reg n A p q
  let B : Nat → Bool := fun q => decide (Rp q)
  let Z : Nat → Bool := fun q => decide (Rp q ∧ Good P F H (H q))
  let X := fillD D B Z
  have hB : ∀ q, B q = true ↔ Rp q := fun q => decide_eq_true_iff
  have hZ : ∀ q, Z q = true ↔ Rp q ∧ Good P F H (H q) := fun q => decide_eq_true_iff
  have hBb : ∀ q, B q = true → q ∈ allIdx n := fun q h => ((hB q).mp h).board
  have hkX : ∀ q, kindAt X q =
      if Z q = true then none else if B q = true then some .b else kindAt D q :=
    kind_fill D hwD B Z hBb
  have hnotA_F : ∀ q, F q = true → A q = false := fun q h =>
    A_false_of_kind hAw (by rw [F_black hcP hF h]; decide)
  have hpb : kindAt P p = some .b := F_black hcP hF hp
  have hRp : Rp p := Reg.refl (hF.pre.board p hp) (hnotA_F p hp)
  -- a black stone of P in the region, not in a hole: black in X
  have hXb : ∀ q, Rp q → H q = 0 → kindAt X q = some .b := by
    intro q hq h0
    rw [hkX q]
    have hz : ¬ Z q = true := fun h => ((hZ q).mp h).2.1 h0
    rw [if_neg hz, if_pos ((hB q).mpr hq)]
  -- the component of a black stone of F in the region stays in the region
  have hcompR : ∀ i, F i = true → Rp i → ∀ m, m ∈ componentD P i → Rp m := by
    intro i hFi hRi m hm
    have hib := F_black hcP hF hFi
    have hconn := (componentD_mem_iff P i .b hib m).mp hm
    clear hm
    induction hconn with
    | refl => exact hRi
    | step _ hqi hqk hadj ih =>
      exact Reg.step ih hqi (A_false_of_kind hAw (by rw [hqk]; decide)) hadj
  -- a good hole meeting the region... every point of a good hole of a stone in the region is in it
  have hholeR : ∀ i, F i = true → Rp i → ∀ a, a ≠ 0 →
      (∀ e, H e = a → ∃ c, c ∈ componentD P i ∧ adjI n e c = true) →
      ∀ e, H e = a → Rp e := by
    intro i hFi hRi a ha hadjI e he
    rcases hadjI e he with ⟨c, hc, hadj⟩
    have hg : Good P F H a := ⟨ha, i, hFi, F_black hcP hF hFi, hadjI⟩
    exact Reg.step (hcompR i hFi hRi c hc) (hF.pre.holeB e (by rw [he]; exact ha))
      (nest hA hF hAw hg he) hadj
  -- the points of Z: a neighbor is in the region
  have hZnb : ∀ e, Z e = true → ∀ q, q ∈ allIdx n → adjI n q e = true →
      Rp q ∧ (F q = true ∨ H q = H e) := by
    intro e he q hqb hadj
    have ⟨hRe, hg⟩ := (hZ e).mp he
    rcases hF.pre.holeNb e q hg.1 hqb hadj with h | h
    · exact ⟨Reg.step hRe hqb (hnotA_F q h) hadj, Or.inl h⟩
    · have hgq : Good P F H (H q) := by rw [h]; exact hg
      exact ⟨Reg.step hRe hqb (nest hA hF hAw hgq rfl) hadj, Or.inr h⟩
  -- the new alive set and its holes
  let F' : Nat → Bool := fun q => decide (∃ i, F i = true ∧ Rp i ∧ q ∈ componentD X i)
  let H' : Nat → Nat := fun q => if Z q = true then H q else 0
  have hF' : ∀ q, F' q = true ↔ ∃ i, F i = true ∧ Rp i ∧ q ∈ componentD X i :=
    fun q => decide_eq_true_iff
  have hXi : ∀ i, F i = true → Rp i → kindAt X i = some .b := fun i hFi hRi =>
    hXb i hRi (hole_zero_of_F hF hFi)
  have hF'k : ∀ q, F' q = true → kindAt X q = some .b := by
    intro q hq
    rcases (hF' q).mp hq with ⟨i, hFi, hRi, hqc⟩
    exact componentD_kind X i .b (hXi i hFi hRi) q hqc
  have hH'z : ∀ e, H' e ≠ 0 → Z e = true := by
    intro e he
    by_cases hz : Z e = true
    · exact hz
    · exact absurd (by show (if Z e = true then H e else 0) = 0; rw [if_neg hz]) he
  have hH'eq : ∀ e, Z e = true → H' e = H e := fun e hz => by
    show (if Z e = true then H e else 0) = H e
    rw [if_pos hz]
  have hXz : ∀ e, Z e = true → kindAt X e = none := fun e hz => by rw [hkX e, if_pos hz]
  -- the members of a P-component of a stone of F are black in X, so in its X-component
  have hgrow : ∀ i, F i = true → Rp i → ∀ m, m ∈ componentD P i → m ∈ componentD X i := by
    intro i hFi hRi
    refine componentD_transport_rel P X .b i (F_black hcP hF hFi) ?_
    intro m hm
    have hmk := componentD_kind P i .b (F_black hcP hF hFi) m hm
    exact hXb m (hcompR i hFi hRi m hm) (hole_zero_of_black hF hmk)
  have hal : Alive X F' H' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · -- board
      intro q hq
      rcases (hF' q).mp hq with ⟨i, hFi, hRi, hqc⟩
      exact ConnK_board hRi.board ((componentD_mem_iff X i .b (hXi i hFi hRi) q).mp hqc)
    · -- stone
      intro q hq
      exact Or.inl (hF'k q hq)
    · -- qcl
      intro i j hi hk
      rw [hF'k i hi] at hk
      exact absurd hk (by decide)
    · -- bcl
      intro i j hi hk
      rw [hF'k i hi] at hk
      exact absurd hk (by decide)
    · -- holeB
      intro e he
      exact ((hZ e).mp (hH'z e he)).1.board
    · -- holeOut
      intro e he
      cases h : F' e with
      | false => rfl
      | true =>
        have h1 := hF'k e h
        rw [hXz e (hH'z e he)] at h1
        exact absurd h1 (by simp)
    · -- holeNb
      intro e q he hqb hadj
      have hze := hH'z e he
      rcases hZnb e hze q hqb hadj with ⟨hRq, hFq | hHq⟩
      · left
        exact (hF' q).mpr ⟨q, hFq, hRq,
          componentD_mem_self X q .b (hXi q hFq hRq)⟩
      · right
        have hg : Good P F H (H q) := by rw [hHq]; exact ((hZ e).mp hze).2
        have hzq : Z q = true := (hZ q).mpr ⟨hRq, hg⟩
        rw [hH'eq q hzq, hH'eq e hze, hHq]
    · -- bholes
      intro q hq _
      rcases (hF' q).mp hq with ⟨i, hFi, hRi, hqc⟩
      have hib := F_black hcP hF hFi
      rcases hF.pre.bholes i hFi hib with ⟨a, b, ha, hb, hab, ⟨ea, hea⟩, ⟨eb, heb⟩, ca, cb⟩
      have hXik := hXi i hFi hRi
      have hsame := componentD_eq_mem X i q .b hRi.board hXik hqc
      have zof : ∀ a', a' ≠ 0 →
          (∀ e, H e = a' → ∃ c, c ∈ componentD P i ∧ adjI n e c = true) →
          ∀ e, H e = a' → Z e = true := fun a' ha' ca' e he =>
        (hZ e).mpr ⟨hholeR i hFi hRi a' ha' ca' e he, by rw [he]; exact ⟨ha', i, hFi, hib, ca'⟩⟩
      have adjX : ∀ a', a' ≠ 0 →
          (∀ e, H e = a' → ∃ c, c ∈ componentD P i ∧ adjI n e c = true) →
          ∀ e, H' e = a' → ∃ c, c ∈ componentD X q ∧ adjI n e c = true := by
        intro a' ha' ca' e he
        have hze := hH'z e (by rw [he]; exact ha')
        rw [hH'eq e hze] at he
        rcases ca' e he with ⟨c, hc, hadj⟩
        exact ⟨c, (hsame c).mpr (hgrow i hFi hRi c hc), hadj⟩
      refine ⟨a, b, ha, hb, hab, ⟨ea, ?_⟩, ⟨eb, ?_⟩, adjX a ha ca, adjX b hb cb⟩
      · rw [hH'eq ea (zof a ha ca ea hea), hea]
      · rw [hH'eq eb (zof b hb cb eb heb), heb]
    · -- qholes
      intro i hi hk
      rw [hF'k i hi] at hk
      exact absurd hk (by decide)
    · -- kinds
      intro e he
      exact Or.inl (hXz e (hH'z e he))
    · -- room
      intro e he
      exact ⟨e, rfl, hXz e (hH'z e he)⟩
  refine ⟨B, Z, hB, ?_, F', H', hal, ?_⟩
  · intro q hq
    have hRq := ((hZ q).mp hq).1
    refine ⟨(hB q).mpr hRq, ?_⟩
    intro r hrb hadj
    exact (hZnb q hq r hrb hadj).1
  · exact (hF' p).mpr ⟨p, hp, hRp, componentD_mem_self X p .b (hXi p hp hRp)⟩

/-- **The same, for a run.** From a position D without q-stones, Black
    moves alone (a run of White alone on the color-swapped display);
    A, alive for White on D, stays alive and white. A stone of an alive
    set of Black at the end lies in an open region of D. -/
theorem noRob_run {D : Display n} (hwD : WFD D) (hcD : IsClassical D)
    {A : Nat → Bool} {HA : Nat → Nat} (hA : Alive (swapD D) A HA)
    (t : Nat) (ht : 0 < t) (ms : List (Option Nat)) (hL : LegalRun (swapD D) t ms)
    (hcP : IsClassical (swapD (whiteRun (swapD D) t ms)))
    {F : Nat → Bool} {H : Nat → Nat} (hF : Alive (swapD (whiteRun (swapD D) t ms)) F H)
    {p : Nat} (hp : F p = true) : Open D A p := by
  have hrun := alive_white_run ms (swapD D) t (swapD_wfd hwD) ht hA hL
  have hAP : Alive (swapD (swapD (whiteRun (swapD D) t ms))) A HA := by
    rw [swapD_swapD]
    exact hrun.1
  refine noRob hwD hcP hAP ?_ hF hp
  intro i hi
  have hb : kindAt (swapD D) i = some .b := by
    rcases hA.pre.stone i hi with h | h
    · exact h
    · rw [kindAt_swapD] at h
      cases hk : kindAt D i with
      | none => rw [hk] at h; exact absurd h (by simp)
      | some k =>
        rw [hk] at h
        cases k with
        | b => exact absurd h (by decide)
        | w => exact absurd h (by decide)
        | r => exact absurd hk (hcD i)
  have hq := hrun.2 i hi hb
  rw [kindAt_swapD, hq]
  rfl

/-- **The same, for a safe stone.** If the position P after Black's run
    is a position (no q-stones, every group has a liberty), a black stone
    that White alone, Black passing, never captures lies in an open
    region of D (it lies in an alive set: `SgoSolo.safe_iff_alive`). -/
theorem noRob_safe {D P : Display n} (hwD : WFD D) (hP : SgoSolo.Pos P)
    {A : Nat → Bool} {HA : Nat → Nat} (hA : Alive (swapD P) A HA)
    (hAw : ∀ i, A i = true → kindAt P i = some .w)
    {t : Nat} (ht : 1 ≤ t) (hst : StampsBelow P t)
    {p : Nat} (hpb : kindAt P p = some .b)
    (hsafe : ∀ ms : List (Option Nat), LegalRun P t ms →
      kindAt (whiteRun P t ms) p = some .b) : Open D A p := by
  rcases (SgoSolo.safe_iff_alive hP ht hst p hpb).mpr hsafe with ⟨F, H, hF, hp⟩
  exact noRob hwD hP.classical hA hAw hF hp

end SgoMate
