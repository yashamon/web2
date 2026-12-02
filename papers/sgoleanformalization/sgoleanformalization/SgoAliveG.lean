/- SgoAliveG.lean — the largest alive set, computed.

   The checkmate count (rule 6.4d) reads alive sets twice: the attacker's alive stones cut
   the board into zones, and a zone is open when some filling holds a stone of the
   defender in an alive set. The engine computes "the largest alive set" by pruning
   (life.js, the trainer's aliveSet): start from every stone of the color and every
   q-stone; drop a chain without two holes all of whose points touch it, and a q-stone
   that is not closed or held; repeat. Here the same pruning, as a function the kernel
   runs (`aliveG`), with its two properties:

   `aliveG_max`: every alive set (SgoLife.Alive) lies inside it;
   `aliveG_alive`: it is alive, with holes labeled by their regions.

   So it is the largest alive set. A hole here is a region (SgoMate.Reg) of the points
   outside the set: only empty points and stones of the other color, an empty point among
   them. The pruning keeps a chain with two such regions all of whose points touch it.
   The pruning only removes what no alive set holds: a hole of an alive set inside the
   current set is a union of regions (`reg_label`). It stops within n*n+1 rounds, each
   round removing a point or none.
-/
import SgoScore

open SgoGo SgoDisplay SgoInv SgoLife SgoMate SgoMateZ SgoScore

namespace SgoAliveG

variable {n : Nat}

/-! ### Regions, computed -/

/-- The mask: the set's points black, the other board points white. -/
def maskD (F : Nat → Bool) : Display n :=
  ⟨(Array.range (n*n)).map fun p => if F p then some (DKind.b, 0) else some (DKind.w, 0)⟩

theorem kind_mask (F : Nat → Bool) (p : Nat) :
    kindAt (maskD F : Display n) p = if p < n*n then (if F p then some .b else some .w) else none := by
  unfold kindAt maskD
  rw [get_map_range]
  by_cases hp : p < n*n
  · rw [if_pos hp, if_pos hp]; by_cases hF : F p = true <;> simp [hF]
  · rw [if_neg hp, if_neg hp]; rfl

/-- The region of e outside F: the white component of the mask. -/
def regionL (n : Nat) (F : Nat → Bool) (e : Nat) : List Nat := componentD (maskD F : Display n) e

theorem conn_reg {F : Nat → Bool} {e : Nat} (he : e ∈ allIdx n) (hF : F e = false) (q : Nat) :
    ConnK (maskD F : Display n) .w e q ↔ Reg n F e q := by
  constructor
  · intro h
    induction h with
    | refl => exact Reg.refl he hF
    | step _ hqb hqk hadj ih =>
      refine Reg.step ih hqb ?_ hadj
      rw [kind_mask, if_pos (mem_allIdx.mp hqb)] at hqk
      cases hq : F _ with
      | false => rfl
      | true => rw [hq] at hqk; simp at hqk
  · intro h
    induction h with
    | refl _ _ => exact ConnK.refl
    | step _ hqb hqF hadj ih =>
      refine ConnK.step ih hqb ?_ hadj
      rw [kind_mask, if_pos (mem_allIdx.mp hqb), hqF]; rfl

theorem mem_regionL (F : Nat → Bool) {e : Nat} (he : e ∈ allIdx n) (hF : F e = false) (q : Nat) :
    q ∈ regionL n F e ↔ Reg n F e q := by
  have hk : kindAt (maskD F : Display n) e = some .w := by
    rw [kind_mask, if_pos (mem_allIdx.mp he), hF]; rfl
  unfold regionL
  rw [componentD_mem_iff _ e .w hk q]
  exact conn_reg he hF q

/-! ### The pruning -/

/-- e lies in a good hole of F: its region holds only empty points and white stones, an
    empty point among them. -/
def goodHoleW (D : Display n) (F : Nat → Bool) (rl : Nat → List Nat) (e : Nat) : Bool :=
  decide (e < n*n) && !F e &&
  (rl e).all (fun q => kindAt D q == none || kindAt D q == some .w) &&
  (rl e).any (fun q => kindAt D q == none)

def goodHole (D : Display n) (F : Nat → Bool) (e : Nat) : Bool := goodHoleW D F (regionL n F) e

/-- Every point of the region of e touches S. -/
def holeAdj (n : Nat) (F : Nat → Bool) (e : Nat) (S : List Nat) : Bool :=
  (regionL n F e).all fun q => S.any fun p => adjI n q p

/-- Two good holes, in different regions, all of whose points touch S; `gh` and `rl` are the
    good holes and the regions (tables, in a round). -/
def twoHolesW (gh : Nat → Bool) (rl : Nat → List Nat) (S : List Nat) : Bool :=
  let hs := (allIdx n).filter fun e => gh e && (rl e).all (fun q => S.any fun p => adjI n q p)
  hs.any fun e1 => let r := rl e1; hs.any fun e2 => !r.contains e2

def twoHoles (D : Display n) (F : Nat → Bool) (S : List Nat) : Bool :=
  twoHolesW (n := n) (goodHole D F) (regionL n F) S

theorem twoHoles_iff {D : Display n} {F : Nat → Bool} {S : List Nat} :
    twoHoles D F S = true ↔ ∃ e1 e2, e1 ∈ allIdx n ∧ goodHole D F e1 = true ∧ holeAdj n F e1 S = true ∧
      e2 ∈ allIdx n ∧ goodHole D F e2 = true ∧ holeAdj n F e2 S = true ∧ (regionL n F e1).contains e2 = false := by
  unfold twoHoles twoHolesW holeAdj
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨e1, ⟨h1, h2, h3⟩, e2, ⟨h4, h5, h6⟩, h7⟩
    exact ⟨e1, e2, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨e1, e2, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨e1, ⟨h1, h2, h3⟩, e2, ⟨h4, h5, h6⟩, h7⟩

/-- What a round keeps: a chain with two holes; a q-stone whose q-stone and black
    neighbours are in the set, and that touches a black stone of the set or has two holes. -/
def keepW (D : Display n) (F gh : Nat → Bool) (rl cl : Nat → List Nat) (i : Nat) : Bool :=
  match kindAt D i with
  | some .b => twoHolesW (n := n) gh rl (cl i)
  | some .r =>
    (allIdx n).all (fun j => !adjI n j i || !(kindAt D j == some .r || kindAt D j == some .b) || F j) &&
    ((allIdx n).any (fun j => adjI n j i && F j && kindAt D j == some .b) || twoHolesW (n := n) gh rl [i])
  | _ => false

def keep (D : Display n) (F : Nat → Bool) (i : Nat) : Bool := keepW D F (goodHole D F) (regionL n F) (componentD D) i

theorem keep_b {D : Display n} {F : Nat → Bool} {i : Nat} (hk : kindAt D i = some .b) :
    keep D F i = twoHoles D F (componentD D i) := by
  unfold keep keepW; rw [hk]; rfl

theorem keep_r {D : Display n} {F : Nat → Bool} {i : Nat} (hk : kindAt D i = some .r) :
    keep D F i = ((allIdx n).all (fun j => !adjI n j i || !(kindAt D j == some .r || kindAt D j == some .b) || F j) &&
      ((allIdx n).any (fun j => adjI n j i && F j && kindAt D j == some .b) || twoHoles D F [i])) := by
  unfold keep keepW; rw [hk]; rfl

def stepF (D : Display n) (F : Nat → Bool) : Nat → Bool := fun i => F i && keep D F i

/-! ### The rounds, on tables -/

/-- A set given by a table. -/
def setOf (a : Array Bool) : Nat → Bool := fun i => a.getD i false

def tabA (G : Nat → Bool) : Array Bool := (Array.range (n*n)).map G

theorem setOf_tabA (G : Nat → Bool) (i : Nat) : setOf (tabA (n := n) G) i = (decide (i < n*n) && G i) := by
  unfold setOf tabA
  by_cases hi : i < n*n
  · simp [Array.getD, Array.size_map, Array.size_range, hi, Array.getElem_map, Array.getElem_range]
  · simp [Array.getD, Array.size_map, Array.size_range, hi]

theorem regionL_oob (F : Nat → Bool) {e : Nat} (he : ¬ e < n*n) : regionL n F e = [] := by
  unfold regionL componentD
  rw [kind_mask, if_neg he]

theorem getD_regions (F : Nat → Bool) (e : Nat) :
    ((Array.range (n*n)).map (regionL n F)).getD e [] = regionL n F e := by
  by_cases he : e < n*n
  · simp [Array.getD, Array.size_map, Array.size_range, he, Array.getElem_map, Array.getElem_range]
  · simp [Array.getD, Array.size_map, Array.size_range, he, regionL_oob F he]

theorem good_oob {D : Display n} {F : Nat → Bool} {e : Nat} (he : ¬ e < n*n) : goodHole D F e = false := by
  unfold goodHole goodHoleW; simp [he]

/-- The chains of D, tabled once. -/
def chains (D : Display n) : Array (List Nat) := (Array.range (n*n)).map (componentD D)

theorem getD_chains (D : Display n) {i : Nat} (hi : i < n*n) : (chains D).getD i [] = componentD D i := by
  unfold chains
  simp [Array.getD, Array.size_map, Array.size_range, hi, Array.getElem_map, Array.getElem_range]

/-- One round: the regions and the good holes tabled once, then every point kept or not. -/
def roundA (D : Display n) (cha : Array (List Nat)) (a : Array Bool) : Array Bool :=
  let F := setOf a
  let ra := (Array.range (n*n)).map (regionL n F)
  let rl := fun e => ra.getD e []
  let gh := tabA (n := n) (goodHoleW D F rl)
  tabA (n := n) fun i => F i && keepW D F (setOf gh) rl (fun j => cha.getD j []) i

theorem round_eq (D : Display n) (a : Array Bool) (i : Nat) :
    setOf (roundA D (chains D) a) i = (decide (i < n*n) && stepF D (setOf a) i) := by
  unfold roundA
  rw [setOf_tabA]
  have hrl : (fun e => ((Array.range (n*n)).map (regionL n (setOf a))).getD e []) = regionL n (setOf a) := by
    funext e; exact getD_regions _ e
  have hgh : setOf (tabA (n := n) (goodHoleW D (setOf a) (regionL n (setOf a)))) = goodHole D (setOf a) := by
    funext e; rw [setOf_tabA]
    by_cases he : e < n*n
    · simp [he, goodHole]
    · simp [he, good_oob (D := D) (F := setOf a) he]
  simp only [hrl, hgh]
  by_cases hi : i < n*n
  · have hc : (chains D).getD i [] = componentD D i := getD_chains D hi
    simp only [hi, decide_true, Bool.true_and, stepF, keep, keepW, hc]
  · simp [hi]

def sameA (a b : Array Bool) : Bool := (allIdx n).all fun i => setOf a i == setOf b i

/-- The rounds, until one changes nothing (at most n*n + 1). -/
def iterA (D : Display n) (cha : Array (List Nat)) : Nat → Array Bool → Array Bool
  | 0, a => a
  | k + 1, a => let b := roundA D cha a; if sameA (n := n) b a then a else iterA D cha k b

/-- The start: every black stone and every q-stone. -/
def cand0 (D : Display n) : Nat → Bool := fun i => kindAt D i == some .b || kindAt D i == some .r

def start (D : Display n) : Array Bool := tabA (n := n) (cand0 D)

/-- **The largest alive set of Black on D** (`aliveG_max`, `aliveG_alive`). -/
def aliveG (D : Display n) : Nat → Bool := setOf (iterA D (chains D) (n*n + 1) (start D))

/-! ### Invariants of the rounds -/

section
variable {D : Display n}

/-- The tables of the rounds hold black stones and q-stones of the board only. -/
def Inv (D : Display n) (a : Array Bool) : Prop :=
  ∀ i, setOf a i = true → i < n*n ∧ (kindAt D i = some .b ∨ kindAt D i = some .r)

theorem inv_start : Inv D (start D) := by
  intro i h
  unfold start at h
  simp only [setOf_tabA, Bool.and_eq_true, decide_eq_true_eq, cand0, Bool.or_eq_true, beq_iff_eq] at h
  exact h

theorem inv_round {a : Array Bool} (h : Inv D a) : Inv D (roundA D (chains D) a) := by
  intro i hi
  rw [round_eq] at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, stepF] at hi
  exact h i hi.2.1

theorem round_sub {a : Array Bool} {i : Nat} (h : setOf (roundA D (chains D) a) i = true) : setOf a i = true := by
  rw [round_eq] at h
  simp only [Bool.and_eq_true, stepF] at h
  exact h.2.1

/-- Points of a region of F (F inside the black and q-stones of D) carry the label of an alive
    set F' ⊆ F: its holes are unions of regions. -/
theorem reg_label {F F' : Nat → Bool} {H : Nat → Nat} (hA : Alive D F' H)
    (hsub : ∀ i, F' i = true → F i = true) {e q : Nat} (he : H e ≠ 0) (hr : Reg n F e q) :
    H q = H e := by
  induction hr with
  | refl _ _ => rfl
  | @step x q hx hqb hqF hadj ih =>
    have hxe : H x ≠ 0 := by rw [ih]; exact he
    rcases hA.pre.holeNb x q hxe hqb hadj with h | h
    · rw [hsub q h] at hqF; exact absurd hqF (by simp)
    · rw [h, ih]

/-- A hole label of an alive set inside F gives a good hole of F touching what the label touches. -/
theorem good_of_label {F F' : Nat → Bool} {H : Nat → Nat} (hA : Alive D F' H)
    (hsub : ∀ i, F' i = true → F i = true)
    (hFk : ∀ i, F i = true → kindAt D i = some .b ∨ kindAt D i = some .r)
    {a : Nat} (ha : a ≠ 0) (hex : ∃ e, H e = a) {S : List Nat}
    (hS : ∀ e, H e = a → ∃ p, p ∈ S ∧ adjI n e p = true) :
    ∃ e, goodHole D F e = true ∧ holeAdj n F e S = true ∧ (∀ q, q ∈ regionL n F e → H q = a) := by
  rcases hex with ⟨e0, he0⟩
  rcases hA.room e0 (by rw [he0]; exact ha) with ⟨e, he, hk⟩
  rw [he0] at he
  have heb : e ∈ allIdx n := hA.pre.holeB e (by rw [he]; exact ha)
  have heF : F e = false := by
    cases h : F e with
    | false => rfl
    | true => rcases hFk e h with h' | h' <;> rw [hk] at h' <;> simp at h'
  have hlab : ∀ q, q ∈ regionL n F e → H q = a := by
    intro q hq
    rw [mem_regionL F heb heF] at hq
    rw [reg_label hA hsub (by rw [he]; exact ha) hq, he]
  refine ⟨e, ?_, ?_, hlab⟩
  · unfold goodHole goodHoleW
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨⟨mem_allIdx.mp heb, heF⟩, ?_⟩, ⟨e, ?_, hk⟩⟩
    · intro q hq
      exact hA.kinds q (by rw [hlab q hq]; exact ha)
    · exact (mem_regionL F heb heF e).mpr (Reg.refl heb heF)
  · unfold holeAdj
    simp only [List.all_eq_true, List.any_eq_true]
    intro q hq
    exact hS q (hlab q hq)

/-- Two hole labels give two holes in different regions. -/
theorem two_of_labels {F F' : Nat → Bool} {H : Nat → Nat} (hA : Alive D F' H)
    (hsub : ∀ i, F' i = true → F i = true)
    (hFk : ∀ i, F i = true → kindAt D i = some .b ∨ kindAt D i = some .r) {S : List Nat}
    {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hea : ∃ e, H e = a) (heb : ∃ e, H e = b)
    (hSa : ∀ e, H e = a → ∃ p, p ∈ S ∧ adjI n e p = true)
    (hSb : ∀ e, H e = b → ∃ p, p ∈ S ∧ adjI n e p = true) :
    twoHoles D F S = true := by
  rcases good_of_label hA hsub hFk ha hea hSa with ⟨e1, hg1, hh1, hl1⟩
  rcases good_of_label hA hsub hFk hb heb hSb with ⟨e2, hg2, hh2, hl2⟩
  have he2b : e2 ∈ allIdx n := by
    unfold goodHole goodHoleW at hg2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg2; exact mem_allIdx.mpr hg2.1.1.1
  have he1b : e1 ∈ allIdx n := by
    unfold goodHole goodHoleW at hg1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1; exact mem_allIdx.mpr hg1.1.1.1
  have hF2 : F e2 = false := by
    unfold goodHole goodHoleW at hg2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg2; exact hg2.1.1.2
  have hF1 : F e1 = false := by
    unfold goodHole goodHoleW at hg1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg1; exact hg1.1.1.2
  have hn : (regionL n F e1).contains e2 = false := by
    cases h : (regionL n F e1).contains e2 with
    | false => rfl
    | true =>
      exfalso
      have hm : e2 ∈ regionL n F e1 := List.contains_iff_mem.mp h
      have h1 := hl1 e2 hm
      have h2 := hl2 e2 ((mem_regionL F he2b hF2 e2).mpr (Reg.refl he2b hF2))
      exact hab (h1.symm.trans h2)
  exact twoHoles_iff.mpr ⟨e1, e2, he1b, hg1, hh1, he2b, hg2, hh2, hn⟩

/-- A round keeps every point of an alive set inside the current set. -/
theorem keep_alive {F F' : Nat → Bool} {H : Nat → Nat} (hA : Alive D F' H)
    (hsub : ∀ i, F' i = true → F i = true)
    (hFk : ∀ i, F i = true → kindAt D i = some .b ∨ kindAt D i = some .r)
    {i : Nat} (hi : F' i = true) : keep D F i = true := by
  rcases hA.pre.stone i hi with hk | hk
  · rw [keep_b hk]
    rcases hA.pre.bholes i hi hk with ⟨a, b, ha, hb, hab, hea, heb, hSa, hSb⟩
    exact two_of_labels hA hsub hFk ha hb hab hea heb
      (fun e he => by rcases hSa e he with ⟨p, hp, hadj⟩; exact ⟨p, hp, hadj⟩)
      (fun e he => by rcases hSb e he with ⟨p, hp, hadj⟩; exact ⟨p, hp, hadj⟩)
  · rw [keep_r hk]
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true]
    constructor
    · intro j hj
      cases hadj : adjI n j i with
      | false => simp
      | true =>
        by_cases hjr : kindAt D j = some .r
        · simp [hsub j (hA.pre.qcl i j hi hk hj hjr hadj)]
        · by_cases hjb : kindAt D j = some .b
          · simp [hsub j (hA.pre.bcl i j hi hk hj hjb hadj)]
          · simp [hjr, hjb]
    · rcases hA.pre.qholes i hi hk with ⟨j, hj, hFj, hjb, hadj⟩ | ⟨a, b, ha, hb, hab, hea, heb, hSa, hSb⟩
      · left
        refine ⟨j, hj, ?_⟩
        simp [hadj, hsub j hFj, hjb]
      · right
        exact two_of_labels hA hsub hFk ha hb hab hea heb
          (fun e he => ⟨i, List.mem_singleton.mpr rfl, hSa e he⟩)
          (fun e he => ⟨i, List.mem_singleton.mpr rfl, hSb e he⟩)

/-- **Every alive set lies in the computed one.** -/
theorem aliveG_max {F' : Nat → Bool} {H : Nat → Nat} (hA : Alive D F' H) :
    ∀ i, F' i = true → aliveG D i = true := by
  have hall : ∀ k (a : Array Bool), Inv D a → (∀ i, F' i = true → setOf a i = true) →
      ∀ i, F' i = true → setOf (iterA D (chains D) k a) i = true := by
    intro k
    induction k with
    | zero => intro a _ h; exact h
    | succ k ih =>
      intro a hinv h
      have hb : ∀ i, F' i = true → setOf (roundA D (chains D) a) i = true := by
        intro i hi
        rw [round_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq, stepF]
        exact ⟨mem_allIdx.mp (hA.pre.board i hi), h i hi, keep_alive hA h (fun j hj => (hinv j hj).2) hi⟩
      show ∀ i, F' i = true → setOf (if sameA (n := n) (roundA D (chains D) a) a then a else iterA D (chains D) k (roundA D (chains D) a)) i = true
      split
      · exact h
      · exact ih _ (inv_round hinv) hb
  refine hall _ _ inv_start ?_
  intro i hi
  unfold start
  rw [setOf_tabA]
  simp only [Bool.and_eq_true, decide_eq_true_eq, cand0, Bool.or_eq_true, beq_iff_eq]
  exact ⟨mem_allIdx.mp (hA.pre.board i hi), hA.pre.stone i hi⟩

/-! ### The rounds stop -/

def Fix (D : Display n) (F : Nat → Bool) : Prop := ∀ i, stepF D F i = F i

def cnt (F : Nat → Bool) : Nat := ((allIdx n).filter F).length

theorem fix_of_same {a : Array Bool} (hinv : Inv D a) (h : sameA (n := n) (roundA D (chains D) a) a = true) :
    Fix D (setOf a) := by
  intro i
  by_cases hi : i < n*n
  · unfold sameA at h
    rw [List.all_eq_true] at h
    have := h i (mem_allIdx.mpr hi)
    rw [beq_iff_eq, round_eq] at this
    simpa [hi] using this
  · have h0 : setOf a i = false := by
      cases h' : setOf a i with
      | false => rfl
      | true => exact absurd (hinv i h').1 hi
    simp [stepF, h0]

theorem iter_fix : ∀ (k : Nat) (a : Array Bool), Inv D a → cnt (n := n) (setOf a) < k →
    Inv D (iterA D (chains D) k a) ∧ Fix D (setOf (iterA D (chains D) k a)) := by
  intro k
  induction k with
  | zero => intro a _ h; omega
  | succ k ih =>
    intro a hinv hc
    show Inv D (if sameA (n := n) (roundA D (chains D) a) a then a else iterA D (chains D) k (roundA D (chains D) a)) ∧
      Fix D (setOf (if sameA (n := n) (roundA D (chains D) a) a then a else iterA D (chains D) k (roundA D (chains D) a)))
    split
    · next hs => exact ⟨hinv, fix_of_same hinv hs⟩
    · next hs =>
      apply ih _ (inv_round hinv)
      have hdrop : ∃ i, i ∈ allIdx n ∧ setOf a i = true ∧ setOf (roundA D (chains D) a) i = false := by
        apply Classical.byContradiction
        intro hno
        apply hs
        unfold sameA
        rw [List.all_eq_true]
        intro i hi
        rw [beq_iff_eq]
        cases h1 : setOf (roundA D (chains D) a) i <;> cases h2 : setOf a i
        · rfl
        · exact absurd ⟨i, hi, h2, h1⟩ hno
        · rw [round_sub h1] at h2; exact absurd h2 (by simp)
        · rfl
      rcases hdrop with ⟨i, hi, h1, h2⟩
      have hlt : ((allIdx n).filter (setOf (roundA D (chains D) a))).length < ((allIdx n).filter (setOf a)).length :=
        SgoSolo.filter_len_lt (fun p _ hp => round_sub hp) ⟨i, hi, h1, h2⟩
      unfold cnt at hc ⊢; omega

theorem aliveG_fix : Inv D (iterA D (chains D) (n*n + 1) (start D)) ∧ Fix D (aliveG D) := by
  apply iter_fix _ _ inv_start
  have h := List.length_filter_le (setOf (start (n := n) D)) (allIdx n)
  have hl : (allIdx n).length = n*n := by simp [allIdx]
  unfold cnt; omega

end

/-! ### The computed set is alive -/

section
variable {D : Display n}

/-- The label of a hole: one more than the first point of its region. -/
def rep (n : Nat) (F : Nat → Bool) (e : Nat) : Nat := (((allIdx n).find? fun p => (regionL n F e).contains p).getD 0)

def label (D : Display n) (F : Nat → Bool) (e : Nat) : Nat := if goodHole D F e then rep n F e + 1 else 0

theorem good_board {F : Nat → Bool} {e : Nat} (h : goodHole D F e = true) : e ∈ allIdx n ∧ F e = false := by
  unfold goodHole goodHoleW at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨mem_allIdx.mpr h.1.1.1, h.1.1.2⟩

/-- Points of one region see the same region. -/
theorem region_same {F : Nat → Bool} {e e' : Nat} (he : e ∈ allIdx n) (hF : F e = false) (hr : Reg n F e e') :
    ∀ q, q ∈ regionL n F e' ↔ q ∈ regionL n F e := by
  have he' : e' ∈ allIdx n := hr.board
  have hF' : F e' = false := reg_notS hr
  intro q
  rw [mem_regionL F he' hF', mem_regionL F he hF]
  exact ⟨fun h => reg_trans hr h, fun h => reg_trans (reg_symm hr) h⟩

theorem good_same {F : Nat → Bool} {e e' : Nat} (he : e ∈ allIdx n) (hF : F e = false) (hr : Reg n F e e') :
    goodHole D F e' = goodHole D F e ∧ rep n F e' = rep n F e := by
  have hs := region_same he hF hr
  have he' : e' ∈ allIdx n := hr.board
  have hF' : F e' = false := reg_notS hr
  have hc : (fun p => (regionL n F e').contains p) = (fun p => (regionL n F e).contains p) := by
    funext p
    cases h1 : (regionL n F e').contains p <;> cases h2 : (regionL n F e).contains p <;> try rfl
    · exact absurd (List.contains_iff_mem.mpr ((hs p).mpr (List.contains_iff_mem.mp h2))) (by rw [h1]; simp)
    · exact absurd (List.contains_iff_mem.mpr ((hs p).mp (List.contains_iff_mem.mp h1))) (by rw [h2]; simp)
  constructor
  · unfold goodHole goodHoleW
    have hall : ((regionL n F e').all fun q => kindAt D q == none || kindAt D q == some .w) =
        ((regionL n F e).all fun q => kindAt D q == none || kindAt D q == some .w) := by
      cases h1 : (regionL n F e').all (fun q => kindAt D q == none || kindAt D q == some .w) <;>
      cases h2 : (regionL n F e).all (fun q => kindAt D q == none || kindAt D q == some .w) <;> try rfl
      · rw [List.all_eq_true] at h2; rw [List.all_eq_false] at h1
        rcases h1 with ⟨q, hq, hn⟩; exact absurd (h2 q ((hs q).mp hq)) hn
      · rw [List.all_eq_true] at h1; rw [List.all_eq_false] at h2
        rcases h2 with ⟨q, hq, hn⟩; exact absurd (h1 q ((hs q).mpr hq)) hn
    have hany : ((regionL n F e').any fun q => kindAt D q == none) =
        ((regionL n F e).any fun q => kindAt D q == none) := by
      cases h1 : (regionL n F e').any (fun q => kindAt D q == none) <;>
      cases h2 : (regionL n F e).any (fun q => kindAt D q == none) <;> try rfl
      · rw [List.any_eq_true] at h2; rw [List.any_eq_false] at h1
        rcases h2 with ⟨q, hq, hn⟩; exact absurd hn (h1 q ((hs q).mpr hq))
      · rw [List.any_eq_true] at h1; rw [List.any_eq_false] at h2
        rcases h1 with ⟨q, hq, hn⟩; exact absurd hn (h2 q ((hs q).mp hq))
    rw [hall, hany, hF', hF]
    simp [mem_allIdx.mp he', mem_allIdx.mp he]
  · unfold rep; rw [hc]

theorem rep_mem {F : Nat → Bool} {e : Nat} (he : e ∈ allIdx n) (hF : F e = false) :
    rep n F e ∈ regionL n F e := by
  unfold rep
  have hsome : ((allIdx n).find? fun p => (regionL n F e).contains p).isSome := by
    rw [List.find?_isSome]
    exact ⟨e, he, List.contains_iff_mem.mpr ((mem_regionL F he hF e).mpr (Reg.refl he hF))⟩
  cases h : (allIdx n).find? (fun p => (regionL n F e).contains p) with
  | none => rw [h] at hsome; simp at hsome
  | some m => exact List.contains_iff_mem.mp (List.find?_some h)

/-- Equal labels: the same region. -/
theorem label_eq {F : Nat → Bool} {e e' : Nat} (h1 : goodHole D F e = true) (h2 : goodHole D F e' = true)
    (h : rep n F e = rep n F e') : Reg n F e e' := by
  rcases good_board h1 with ⟨he, hF⟩
  rcases good_board h2 with ⟨he', hF'⟩
  have m1 := (mem_regionL F he hF _).mp (rep_mem he hF)
  have m2 := (mem_regionL F he' hF' _).mp (rep_mem he' hF')
  rw [h] at m1
  exact reg_trans m1 (reg_symm m2)

theorem label_ne_zero {F : Nat → Bool} {e : Nat} : label D F e ≠ 0 ↔ goodHole D F e = true := by
  unfold label
  cases h : goodHole D F e <;> simp

/-- Two holes of `twoHoles` carry two labels, each touching S. -/
theorem labels_of_two {F : Nat → Bool} {S : List Nat} (h : twoHoles D F S = true) :
    ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (∃ e, label D F e = a) ∧ (∃ e, label D F e = b) ∧
      (∀ e, label D F e = a → ∃ p, p ∈ S ∧ adjI n e p = true) ∧
      (∀ e, label D F e = b → ∃ p, p ∈ S ∧ adjI n e p = true) := by
  rcases twoHoles_iff.mp h with ⟨e1, e2, _, hg1, hh1, _, hg2, hh2, hn⟩
  rcases good_board hg1 with ⟨he1, hF1⟩
  rcases good_board hg2 with ⟨he2, hF2⟩
  have hadj : ∀ e1, goodHole D F e1 = true → holeAdj n F e1 S = true →
      ∀ e, label D F e = label D F e1 → ∃ p, p ∈ S ∧ adjI n e p = true := by
    intro e1 hg1 hh1 e he
    have hg : goodHole D F e = true := label_ne_zero.mp (by rw [he]; exact label_ne_zero.mpr hg1)
    have hrep : rep n F e1 = rep n F e := by
      unfold label at he; rw [if_pos hg, if_pos hg1] at he; omega
    have hr := label_eq hg1 hg hrep
    rcases good_board hg1 with ⟨hb1, hf1⟩
    have hm := (mem_regionL F hb1 hf1 e).mpr hr
    unfold holeAdj at hh1
    rw [List.all_eq_true] at hh1
    have := hh1 e hm
    rw [List.any_eq_true] at this
    exact this
  refine ⟨label D F e1, label D F e2, label_ne_zero.mpr hg1, label_ne_zero.mpr hg2, ?_, ⟨e1, rfl⟩, ⟨e2, rfl⟩,
    hadj e1 hg1 hh1, hadj e2 hg2 hh2⟩
  intro heq
  unfold label at heq; rw [if_pos hg1, if_pos hg2] at heq
  have hr := label_eq hg1 hg2 (by omega)
  have hm := (mem_regionL F he1 hF1 e2).mpr hr
  rw [List.contains_iff_mem.mpr hm] at hn
  exact absurd hn (by simp)

/-- **The computed set is alive**, its holes labeled by their regions. -/
theorem aliveG_alive : Alive D (aliveG D) (label D (aliveG D)) := by
  have hfix := (aliveG_fix (D := D)).2
  have hsub : ∀ i, aliveG D i = true → i < n*n ∧ (kindAt D i = some .b ∨ kindAt D i = some .r) :=
    fun i hi => (aliveG_fix (D := D)).1 i hi
  generalize aliveG D = F at hfix hsub ⊢
  have hkeep : ∀ i, F i = true → keep D F i = true := by
    intro i hi
    have h := hfix i
    unfold stepF at h
    rw [hi] at h
    simpa using h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; exact mem_allIdx.mpr (hsub i hi).1
  · intro i hi; exact (hsub i hi).2
  · intro i j hi hk hj hjr hadj
    have h := hkeep i hi
    rw [keep_r hk] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have := h.1 j hj
    simpa [hadj, hjr] using this
  · intro i j hi hk hj hjb hadj
    have h := hkeep i hi
    rw [keep_r hk] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have := h.1 j hj
    simpa [hadj, hjb] using this
  · intro e he; exact (good_board (label_ne_zero.mp he)).1
  · intro e he; exact (good_board (label_ne_zero.mp he)).2
  · intro e q he hq hadj
    have hg := label_ne_zero.mp he
    rcases good_board hg with ⟨heb, heF⟩
    cases hFq : F q with
    | true => left; rfl
    | false =>
      right
      have hr : Reg n F e q := Reg.step (Reg.refl heb heF) hq hFq hadj
      rcases good_same (D := D) heb heF hr with ⟨hgq, hrq⟩
      unfold label; rw [hgq, hrq]
  · intro i hi hk
    have h := hkeep i hi
    rw [keep_b hk] at h
    exact labels_of_two h
  · intro i hi hk
    have h := hkeep i hi
    rw [keep_r hk] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
    rcases h.2 with ⟨j, hj, hjj⟩ | h2
    · left
      simp only [Bool.and_eq_true, beq_iff_eq] at hjj
      exact ⟨j, hj, hjj.1.2, hjj.2, hjj.1.1⟩
    · right
      rcases labels_of_two h2 with ⟨a, b, ha, hb, hab, hea, heb, hSa, hSb⟩
      refine ⟨a, b, ha, hb, hab, hea, heb, ?_, ?_⟩
      · intro e he; rcases hSa e he with ⟨p, hp, hadj⟩; rw [List.mem_singleton.mp hp] at hadj; exact hadj
      · intro e he; rcases hSb e he with ⟨p, hp, hadj⟩; rw [List.mem_singleton.mp hp] at hadj; exact hadj
  · intro e he
    have hg := label_ne_zero.mp he
    rcases good_board hg with ⟨heb, heF⟩
    unfold goodHole goodHoleW at hg
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
    exact hg.1.2 e ((mem_regionL F heb heF e).mpr (Reg.refl heb heF))
  · intro e he
    have hg := label_ne_zero.mp he
    rcases good_board hg with ⟨heb, heF⟩
    have hg' := hg
    unfold goodHole goodHoleW at hg'
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hg'
    rcases hg'.2 with ⟨e', hm, hk⟩
    refine ⟨e', ?_, hk⟩
    have hr := (mem_regionL F heb heF e').mp hm
    rcases good_same (D := D) heb heF hr with ⟨hgq, hrq⟩
    unfold label; rw [hgq, hrq]

end

end SgoAliveG
