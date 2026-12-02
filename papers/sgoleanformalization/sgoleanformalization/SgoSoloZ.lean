/- SgoSoloZ.lean — the converse of the life theorem, inside a sealed zone.

   Part of the clean-zone proof of the checkmate count (PLAN_MATEZ.md,
   step 5). SgoSolo proves: in a position, White alone, Black passing,
   can reach a position whose black stones form an alive set. Here White
   may move only inside a zone Z.

   `ZPos Z A`: A is a position (no q-stones, every chain has a liberty);
   outside Z there is no black stone; the neighbors of Z outside Z are
   white; the chain of a white stone outside Z has an empty neighbor
   outside Z. Moves inside Z never change the outside (`ZStep.out`), so
   the wall never dies.

   `zconverse`: White, moving only in Z, can reach a position whose black
   stones form an alive set of the first position, with holes in Z.

   The proof is SgoSolo's, with the moves restricted to Z. The measure is
   the same. In a minimal position a white chain next to an empty point
   of Z has that point as its only liberty (`ZMin.only_lib`), so a chain
   through the wall is next to no empty point of Z, and a region (an
   empty point of Z with the white chains whose only liberty it is) lies
   in Z (`ZMin.region_in`). A liberty of a black chain lies in Z
   (`lib_in`). The rest is SgoSolo's argument word for word.
-/
import SgoSolo

open SgoGo SgoDisplay SgoInv SgoSwap SgoSolo

namespace SgoSoloZ

variable {n : Nat}

/-- A position with a sealed zone Z. -/
structure ZPos (Z : Nat → Prop) (A : Display n) : Prop where
  pos : Pos A
  zb : ∀ x, Z x → x < n*n
  nob : ∀ x, ¬ Z x → kindAt A x ≠ some .b
  shut : ∀ u v, Z u → v ∈ allIdx n → adjI n v u = true → ¬ Z v → kindAt A v = some .w
  wall : ∀ v, ¬ Z v → kindAt A v = some .w →
    ∃ l g, l ∈ allIdx n ∧ ¬ Z l ∧ kindAt A l = none ∧ g ∈ componentD A v ∧ adjI n l g = true

/-- One move of White alone, in Z. -/
def ZStep (Z : Nat → Prop) (A B : Display n) : Prop :=
  ∃ i, Z i ∧ i < n*n ∧ goMoveN n A .w i = some B

/-- Any number of moves of White alone, in Z. -/
inductive ZReach (Z : Nat → Prop) : Display n → Display n → Prop
  | refl (A : Display n) : ZReach Z A A
  | step {A B C : Display n} : ZReach Z A B → ZStep Z B C → ZReach Z A C

theorem ZReach.trans {Z : Nat → Prop} {A B C : Display n} (h1 : ZReach Z A B)
    (h2 : ZReach Z B C) : ZReach Z A C := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact ZReach.step ih hs

/-- White cannot lower the measure from Q, moving in Z. -/
def ZMin (Z : Nat → Prop) (Q : Display n) : Prop :=
  ∀ Q', ZReach Z Q Q' → measure Q ≤ measure Q'

/-! ### The outside never changes -/

/-- A white chain with an empty neighbor other than the move keeps its stones. -/
theorem move_white_keep {A B : Display n} (hA : Pos A) {i : Nat} (hi : i < n*n)
    (hm : goMoveN n A .w i = some B) {x : Nat} (hx : kindAt A x = some .w)
    {l g : Nat} (hlb : l ∈ allIdx n) (hli : l ≠ i) (hl : kindAt A l = none)
    (hg : g ∈ componentD A x) (hadj : adjI n l g = true) :
    ∀ z, z ∈ componentD A x → kindAt B z = some .w := by
  intro z hz
  have hzw := componentD_kind A x .w hx z hz
  have hie := move_empty hm
  have hne : ∀ q, kindAt A q = some .w → q ≠ i := by
    intro q hq h; rw [h, hie] at hq; exact absurd hq (by simp)
  have hag : ∀ q, q ∈ allIdx n → kindAt A q = some .w → kindAt (placedN n A .w i) q = some .w :=
    fun q _ hq => by rw [kindAt_placedN_ne A .w i q (hne q hq)]; exact hq
  cases hs : suicideN n A .w i with
  | false =>
    have hB : B = afterCapN n A .w i := by rw [goMoveN_result A .w i B hm, hs]; rfl
    have hzb := SgoLife.mem_allIdx.mp (componentD_board (board_of_kind hA.wfd hx) hx hz)
    rw [hB, kindAt_afterCapN A .w i z hzb]
    have hnd : ¬ (deadOppN n A .w i).contains z = true := by
      intro hc
      rcases (mem_deadOppN_iff A .w i z).mp (List.contains_iff_mem.mp hc) with ⟨_, hk, _⟩
      rw [hag z (board_of_kind hA.wfd hzw) hzw] at hk
      exact absurd hk (by decide)
    rw [if_neg hnd]
    exact hag z (board_of_kind hA.wfd hzw) hzw
  | true =>
    have h := move_self hA hi hm hs
    rw [h.2.2 z]
    have hnot : z ∉ componentD (placedN n A .w i) i := by
      intro hzi
      have hPi := kindAt_placedN_self A .w i hA.wfd hi
      have hib := SgoLife.mem_allIdx.mpr hi
      have hxP : kindAt (placedN n A .w i) x = some .w := hag x (board_of_kind hA.wfd hx) hx
      -- the chain of x on the placed display is the chain of i
      have hzx : z ∈ componentD (placedN n A .w i) x :=
        (componentD_mem_iff _ x .w hxP z).mpr
          (ConnK_transport A _ .w hag ((componentD_mem_iff A x .w hx z).mp hz))
      have hgx : g ∈ componentD (placedN n A .w i) x :=
        (componentD_mem_iff _ x .w hxP g).mpr
          (ConnK_transport A _ .w hag ((componentD_mem_iff A x .w hx g).mp hg))
      have e1 := componentD_eq_mem _ i z .w hib hPi hzi
      have e2 := componentD_eq_mem _ x z .w (board_of_kind hA.wfd hx) hxP hzx
      have hgi : g ∈ componentD (placedN n A .w i) i := (e1 g).mp ((e2 g).mpr hgx)
      have h1 := (noLibD_eq_false_iff _ _).mpr
        ⟨l, hlb, by rw [occD_placedN_ne A .w i l hli]; exact SgoLife.occ_false_of_kind hl,
          g, hgi, hadj⟩
      rw [h.2.1] at h1
      exact Bool.noConfusion h1
    rw [if_neg hnot]
    exact hzw

/-- A move in Z changes nothing outside Z. -/
theorem ZStep.out {Z : Nat → Prop} {A B : Display n} (hA : ZPos Z A) (h : ZStep Z A B) :
    ∀ x, ¬ Z x → kindAt B x = kindAt A x := by
  rcases h with ⟨i, hiZ, hi, hm⟩
  intro x hx
  have hxi : x ≠ i := fun h => hx (h ▸ hiZ)
  cases hk : kindAt A x with
  | none =>
    cases ho : occD B x with
    | false => exact kindAt_none_of_empty B x ho
    | true =>
      rw [kindAt_standing A .w i B hm x ho, kindAt_placedN_ne A .w i x hxi, hk]
  | some k =>
    cases k with
    | b => exact absurd hk (hA.nob x hx)
    | r => exact absurd hk (hA.pos.classical x)
    | w =>
      rcases hA.wall x hx hk with ⟨l, g, hlb, hl, hle, hg, hadj⟩
      exact move_white_keep hA.pos hi hm hk hlb (fun h => hl (h ▸ hiZ)) hle hg hadj x
        (componentD_mem_self A x .w hk)

/-- A move in Z keeps the setting. -/
theorem ZStep.zpos {Z : Nat → Prop} {A B : Display n} (hA : ZPos Z A) (h : ZStep Z A B) :
    ZPos Z B := by
  have hout := h.out hA
  rcases h with ⟨i, hiZ, hi, hm⟩
  refine ⟨Step.pos ⟨i, hi, hm⟩ hA.pos, hA.zb, fun x hx => by rw [hout x hx]; exact hA.nob x hx,
    fun u v hu hvb hadj hv => by rw [hout v hv]; exact hA.shut u v hu hvb hadj hv, ?_⟩
  intro v hv hvw
  rw [hout v hv] at hvw
  rcases hA.wall v hv hvw with ⟨l, g, hlb, hl, hle, hg, hadj⟩
  have hkeep := move_white_keep hA.pos hi hm hvw hlb (fun h => hl (h ▸ hiZ)) hle hg hadj
  refine ⟨l, g, hlb, hl, by rw [hout l hl]; exact hle, ?_, hadj⟩
  exact componentD_transport_rel A B .w v hvw hkeep g hg

theorem ZReach.zpos {Z : Nat → Prop} {A B : Display n} (h : ZReach Z A B) (hA : ZPos Z A) :
    ZPos Z B := by
  induction h with
  | refl => exact hA
  | step _ hs ih => exact hs.zpos ih

theorem ZReach.reach {Z : Nat → Prop} {A B : Display n} (h : ZReach Z A B) : Reach A B := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hs ih =>
    rcases hs with ⟨i, _, hi, hm⟩
    exact Reach.step ih ⟨i, hi, hm⟩

/-- A liberty of a black chain lies in Z. -/
theorem lib_in {Z : Nat → Prop} {Q : Display n} (hZ : ZPos Z Q) {p g y : Nat}
    (hp : kindAt Q p = some .b) (hg : g ∈ componentD Q p) (hyb : y ∈ allIdx n)
    (hye : kindAt Q y = none) (hadj : adjI n y g = true) : Z y := by
  have hgk := componentD_kind Q p .b hp g hg
  have hgZ : Z g := Classical.byContradiction fun h => hZ.nob g h hgk
  apply Classical.byContradiction
  intro hy
  rw [hZ.shut g y hgZ hyb hadj hy] at hye
  exact absurd hye (by simp)

/-! ### The minimal position -/

section
variable {Z : Nat → Prop}

/-- White can reach, in Z, a position from which he cannot lower the measure in Z. -/
theorem zexists_min (A : Display n) : ∃ Q, ZReach Z A Q ∧ ZMin Z Q := by
  have key : ∀ (k : Nat) (A : Display n), measure A ≤ k → ∃ Q, ZReach Z A Q ∧ ZMin Z Q := by
    intro k
    induction k with
    | zero =>
      intro A hk
      exact ⟨A, ZReach.refl A, fun Q' _ => by omega⟩
    | succ k ih =>
      intro A hk
      by_cases hmin : ZMin Z A
      · exact ⟨A, ZReach.refl A, hmin⟩
      · rcases Classical.not_forall.mp hmin with ⟨Q', hQ'⟩
        have hr : ZReach Z A Q' :=
          Classical.byContradiction fun hn => hQ' (fun h => absurd h hn)
        have hlt : measure Q' < measure A :=
          Nat.lt_of_not_le (fun hle => hQ' (fun _ => hle))
        rcases ih Q' (by omega) with ⟨Q, hQ, hQmin⟩
        exact ⟨Q, hr.trans hQ, hQmin⟩
  exact key (measure A) A (Nat.le_refl _)

theorem ZMin.of_reach {Q Q' : Display n} (hQ : ZMin Z Q) (h : ZReach Z Q Q')
    (he : measure Q' = measure Q) : ZMin Z Q' := by
  intro Q'' h'
  rw [he]
  exact hQ Q'' (h.trans h')

/-- From a minimal position no move of White in Z captures, and every such move is a
    self-capture. -/
theorem ZMin.self {Q : Display n} (hQ : ZMin Z Q) (hP : Pos Q) {i : Nat} (hiZ : Z i)
    (hi : i < n*n) (he : kindAt Q i = none) :
    deadOppN n Q .w i = [] ∧
    noLibD (placedN n Q .w i) (componentD (placedN n Q .w i) i) = true := by
  rcases move_exists Q i he with ⟨B, hm⟩
  have hle : measure Q ≤ measure B := hQ B (ZReach.step (ZReach.refl Q) ⟨i, hiZ, hi, hm⟩)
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

/-- In a minimal position every neighbor of an empty point of Z is a stone. -/
theorem ZMin.nb_occ {Q : Display n} (hQ : ZMin Z Q) (hP : Pos Q) {i q : Nat} (hiZ : Z i)
    (hi : i < n*n) (he : kindAt Q i = none) (hq : q ∈ allIdx n) (hadj : adjI n q i = true) :
    kindAt Q q ≠ none := by
  intro hqe
  have hnl := (hQ.self hP hiZ hi he).2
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

/-- In a minimal position a white chain next to an empty point i of Z has no other liberty. -/
theorem ZMin.only_lib {Q : Display n} (hQ : ZMin Z Q) (hP : Pos Q) {i w : Nat} (hiZ : Z i)
    (hi : i < n*n)
    (he : kindAt Q i = none) (hwb : w ∈ allIdx n) (hw : kindAt Q w = some .w)
    (hadj : adjI n w i = true) {e g : Nat} (heb : e ∈ allIdx n)
    (hg : g ∈ componentD Q w) (hge : adjI n e g = true) (hee : kindAt Q e = none) :
    e = i := by
  apply Classical.byContradiction
  intro hne
  have hnl := (hQ.self hP hiZ hi he).2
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

/-- In a minimal position the white chain of a stone placed on an empty point of Z lies in Z:
    a chain through the wall would give it a liberty. -/
theorem ZMin.region_in {Q : Display n} (hQ : ZMin Z Q) (hZ : ZPos Z Q) {y : Nat} (hyZ : Z y)
    (hye : kindAt Q y = none) {z : Nat} (hz : z ∈ componentD (placedN n Q .w y) y) : Z z := by
  have hP := hZ.pos
  have hyl := hZ.zb y hyZ
  have hyb := SgoLife.mem_allIdx.mpr hyl
  have hnl := (hQ.self hP hyZ hyl hye).2
  have hPy := kindAt_placedN_self Q .w y hP.wfd hyl
  apply Classical.byContradiction
  intro hzZ
  have hzy : z ≠ y := fun h => hzZ (h ▸ hyZ)
  have hzw : kindAt Q z = some .w := by
    have h1 := componentD_kind _ y .w hPy z hz
    rw [kindAt_placedN_ne Q .w y z hzy] at h1
    exact h1
  rcases hZ.wall z hzZ hzw with ⟨l, g, hlb, hl, hle, hg, hadj⟩
  have hly : l ≠ y := fun h => hl (h ▸ hyZ)
  have hag : ∀ q, q ∈ allIdx n → kindAt Q q = some .w → kindAt (placedN n Q .w y) q = some .w := by
    intro q _ hq
    have hqy : q ≠ y := by intro h; rw [h, hye] at hq; exact absurd hq (by simp)
    rw [kindAt_placedN_ne Q .w y q hqy]; exact hq
  have hzP : kindAt (placedN n Q .w y) z = some .w := hag z (board_of_kind hP.wfd hzw) hzw
  have hgz : g ∈ componentD (placedN n Q .w y) z :=
    (componentD_mem_iff _ z .w hzP g).mpr
      (ConnK_transport Q _ .w hag ((componentD_mem_iff Q z .w hzw g).mp hg))
  have heq := componentD_eq_mem _ y z .w hyb hPy hz
  have h1 := (noLibD_eq_false_iff _ _).mpr
    ⟨l, hlb, by rw [occD_placedN_ne Q .w y l hly]; exact SgoLife.occ_false_of_kind hle,
      g, (heq g).mp hgz, hadj⟩
  rw [hnl] at h1
  exact Bool.noConfusion h1

/-! ### Roots and regions -/

/-- y, a point of Z, is a liberty of the white chain of w. -/
def ZRoot (Z : Nat → Prop) (Q : Display n) (w y : Nat) : Prop :=
  kindAt Q w = some .w ∧ y ∈ allIdx n ∧ Z y ∧ kindAt Q y = none ∧
    ∃ g, g ∈ componentD Q w ∧ adjI n y g = true

theorem ZRoot.root {Q : Display n} {w y : Nat} (h : ZRoot Z Q w y) : IsRoot Q w y :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- In a minimal position a white chain has at most one root. -/
theorem ZMin.root_unique {Q : Display n} (hQ : ZMin Z Q) (hP : Pos Q) {w y y' : Nat}
    (h : ZRoot Z Q w y) (h' : ZRoot Z Q w y') : y' = y := by
  rcases h with ⟨hw, hyb, hyZ, hye, g, hg, hadj⟩
  rcases h' with ⟨_, hyb', _, hye', g', hg', hadj'⟩
  have hwb := board_of_kind hP.wfd hw
  have hgk := componentD_kind Q w .w hw g hg
  have hgb := componentD_board hwb hw hg
  have heq := componentD_eq_mem Q w g .w hwb hw hg
  exact hQ.only_lib hP hyZ (SgoLife.mem_allIdx.mp hyb) hye hgb hgk (adjI_symm hadj)
    hyb' ((heq g').mpr hg') hadj' hye'

open Classical in
/-- The label of a point: an empty point of Z is its own root; a white stone has the root of its
    chain, if it has one in Z; everything else has none. -/
noncomputable def zlab (Z : Nat → Prop) (Q : Display n) (e : Nat) : Nat :=
  if kindAt Q e = none then (if e < n*n ∧ Z e then e + 1 else 0)
  else if h : ∃ y, ZRoot Z Q e y then Classical.choose h + 1 else 0

theorem zlab_empty {Q : Display n} {e : Nat} (he : kindAt Q e = none) (hb : e < n*n)
    (hZ : Z e) : zlab Z Q e = e + 1 := by
  unfold zlab
  rw [if_pos he, if_pos ⟨hb, hZ⟩]

theorem zlab_white {Q : Display n} (hQ : ZMin Z Q) (hP : Pos Q) {w y : Nat}
    (h : ZRoot Z Q w y) : zlab Z Q w = y + 1 := by
  have hne : ¬ kindAt Q w = none := by
    rw [h.1]
    simp
  have hex : ∃ y, ZRoot Z Q w y := ⟨y, h⟩
  unfold zlab
  rw [if_neg hne, dif_pos hex]
  rw [hQ.root_unique hP h (Classical.choose_spec hex)]

theorem zlab_cases {Q : Display n} {e : Nat} (h : zlab Z Q e ≠ 0) :
    (kindAt Q e = none ∧ e < n*n ∧ Z e) ∨ (∃ y, ZRoot Z Q e y) := by
  unfold zlab at h
  by_cases he : kindAt Q e = none
  · rw [if_pos he] at h
    by_cases hb : e < n*n ∧ Z e
    · exact Or.inl ⟨he, hb.1, hb.2⟩
    · rw [if_neg hb] at h
      exact absurd rfl h
  · rw [if_neg he] at h
    by_cases hex : ∃ y, ZRoot Z Q e y
    · exact Or.inr hex
    · rw [dif_neg hex] at h
      exact absurd rfl h

/-- The move of White on an empty point of Z of a minimal position: the white chain of the
    stone on P is removed, and nothing else changes. -/
theorem ZMin.move {Q : Display n} (hQ : ZMin Z Q) (hP : Pos Q) {i : Nat} (hiZ : Z i)
    (hi : i < n*n) (he : kindAt Q i = none) :
    ∃ B, goMoveN n Q .w i = some B ∧ ∀ z, kindAt B z =
      if z ∈ componentD (placedN n Q .w i) i then none else kindAt Q z := by
  rcases move_exists Q i he with ⟨B, hm⟩
  have h := hQ.self hP hiZ hi he
  have hs : suicideN n Q .w i = true := by
    rw [suicide_eq hP.wfd h.1]
    exact h.2
  exact ⟨B, hm, (move_self hP hi hm hs).2.2⟩

/-- A labelled point lies in Z. -/
theorem ZMin.lab_in {Q : Display n} (hQ : ZMin Z Q) (hZ : ZPos Z Q) {e : Nat}
    (h : zlab Z Q e ≠ 0) : Z e := by
  rcases zlab_cases h with ⟨_, _, he⟩ | ⟨y, hr⟩
  · exact he
  · exact hQ.region_in hZ hr.2.2.1 hr.2.2.2.1 (region_facts hZ.pos hr.root).2.2.2.2.1

/-! ### The swap -/

/-- The displays met while the region of y is refilled, White moving in Z. -/
structure ZFill (Z : Nat → Prop) (Q : Display n) (y x : Nat) (E : Display n) : Prop where
  reach : ZReach Z Q E
  pos : Pos E
  out : ∀ z, z ∉ componentD (placedN n Q .w y) y → kindAt E z = kindAt Q z
  inn : ∀ z, z ∈ componentD (placedN n Q .w y) y →
    kindAt E z = none ∨ kindAt E z = some .w
  hole : kindAt E x = none


/-- One stone of the refill. -/
theorem ZFill.step {Q E : Display n} (hQ : ZMin Z Q) (hZ : ZPos Z Q) {x y : Nat}
    (hroot : ZRoot Z Q x y) (hE : ZFill Z Q y x E) {t : Nat}
    (ht : t ∈ componentD (placedN n Q .w y) y) (htx : t ≠ x)
    (hte : kindAt E t = none) :
    ∃ E', ZFill Z Q y x E' ∧
      ∀ z, kindAt E' z = if z = t then some .w else kindAt E z := by
  have hP := hZ.pos
  obtain ⟨hPy, hRy, hRb, hRw, hRx, hxy⟩ := region_facts hP hroot.root
  have hye : kindAt Q y = none := hroot.2.2.2.1
  have hyb : y ∈ allIdx n := hroot.2.1
  have hi : t < n*n := SgoLife.mem_allIdx.mp (hRb t ht)
  rcases move_exists E t hte with ⟨B, hm⟩
  have hreach : ZReach Z Q B :=
    ZReach.step hE.reach ⟨t, hQ.region_in hZ hroot.2.2.1 hroot.2.2.2.1 ht, hi, hm⟩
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
theorem ZFill.list {Q : Display n} (hQ : ZMin Z Q) (hZ : ZPos Z Q) {x y : Nat}
    (hroot : ZRoot Z Q x y) (ts : List Nat) :
    ∀ (E : Display n), ZFill Z Q y x E → ts.Nodup →
    (∀ t, t ∈ ts → t ∈ componentD (placedN n Q .w y) y ∧ t ≠ x ∧ kindAt E t = none) →
    ∃ E', ZFill Z Q y x E' ∧
      ∀ z, kindAt E' z = if z ∈ ts then some .w else kindAt E z := by
  induction ts with
  | nil =>
    intro E hE _ _
    exact ⟨E, hE, fun z => by rw [if_neg (List.not_mem_nil z)]⟩
  | cons t ts ih =>
    intro E hE hnd hts
    have hnd' := List.nodup_cons.mp hnd
    have ht := hts t (List.mem_cons_self t ts)
    rcases ZFill.step hQ hZ hroot hE ht.1 ht.2.1 ht.2.2 with ⟨E1, hE1, hk1⟩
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


/-- **The swap.** In a minimal position let y be the root of the white
    stone x. White can reach a minimal position with the same stones,
    except that y is white and x is empty. -/
theorem ZMin.swap {Q : Display n} (hQ : ZMin Z Q) (hZ : ZPos Z Q) {x y : Nat}
    (hroot : ZRoot Z Q x y) :
    ∃ Q', ZReach Z Q Q' ∧ ZMin Z Q' ∧ ZPos Z Q' ∧
      ∀ z, kindAt Q' z =
        if z = y then some .w else if z = x then none else kindAt Q z := by
  have hP := hZ.pos
  obtain ⟨_, hRy, hRb, hRw, hRx, hxy⟩ := region_facts hP hroot.root
  have hx : kindAt Q x = some .w := hroot.1
  have hyb : y ∈ allIdx n := hroot.2.1
  have hye : kindAt Q y = none := hroot.2.2.2.1
  have hyl := SgoLife.mem_allIdx.mp hyb
  -- White plays y: the region empties
  rcases hQ.move hP hroot.2.2.1 hyl hye with ⟨B1, hm1, hk1⟩
  have hF1 : ZFill Z Q y x B1 := by
    refine ⟨ZReach.step (ZReach.refl Q) ⟨y, hroot.2.2.1, hyl, hm1⟩, Step.pos ⟨y, hyl, hm1⟩ hP, ?_, ?_, ?_⟩
    · intro z hz
      rw [hk1 z, if_neg hz]
    · intro z hz
      rw [hk1 z, if_pos hz]
      exact Or.inl rfl
    · rw [hk1 x, if_pos hRx]
  -- then the points of the region other than x
  rcases ZFill.list hQ hZ hroot (others Q y x) B1 hF1 (others_nodup Q y x) (fun t ht => by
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
    unfold SgoSolo.measure
    rw [hb, hw]
  exact ⟨Q', hF'.reach, hQ.of_reach hF'.reach hme, hF'.reach.zpos hZ, hkQ'⟩


/-- y is a thin liberty of the black group of p: an empty point of Z, every point of whose
    region is next to the group. -/
def ZThin (Z : Nat → Prop) (Q : Display n) (p y : Nat) : Prop :=
  y ∈ allIdx n ∧ Z y ∧ kindAt Q y = none ∧
    ∀ e, zlab Z Q e = y + 1 → ∃ g, g ∈ componentD Q p ∧ adjI n e g = true

/-- In a minimal position: the black group of p has two thin
    liberties; or White can reach a minimal position in which it has a
    liberty less, and whose thin liberties are thin liberties here. -/
theorem ZMin.thin_step {Q : Display n} (hQ : ZMin Z Q) (hZ : ZPos Z Q) {p : Nat}
    (hp : kindAt Q p = some .b) :
    (∃ y1 y2, y1 ≠ y2 ∧ ZThin Z Q p y1 ∧ ZThin Z Q p y2) ∨
    (∃ Q' : Display n, ZMin Z Q' ∧ ZPos Z Q' ∧ kindAt Q' p = some .b ∧
      nlib Q' p < nlib Q p ∧ ∀ y, ZThin Z Q' p y → ZThin Z Q p y) := by
  have hP := hZ.pos
  have hpb := board_of_kind hP.wfd hp
  by_cases hall : ∀ y, y ∈ allIdx n → isLib Q p y = true → ZThin Z Q p y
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
      have hd := (hQ.self hP (lib_in hZ hp hr1 hy1b hy1e hadj1) hy1l hy1e).1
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
    have hnt : ¬ ZThin Z Q p y := fun ht => hy (fun _ _ => ht)
    rcases isLib_iff.mp hl with ⟨hye, g0, hg0, hadj0⟩
    have hyZ : Z y := lib_in hZ hp hg0 hyb hye hadj0
    -- a point of the region of y that is not next to the group
    have hex : ∃ x, zlab Z Q x = y + 1 ∧ ¬ ∃ g, g ∈ componentD Q p ∧ adjI n x g = true := by
      apply Classical.byContradiction
      intro hno
      exact hnt ⟨hyb, hyZ, hye, fun e he => Classical.byContradiction fun hn => hno ⟨e, he, hn⟩⟩
    rcases hex with ⟨x, hlx, hxn⟩
    have hxy : x ≠ y := fun h => hxn ⟨g0, hg0, h ▸ hadj0⟩
    have hroot : ZRoot Z Q x y := by
      rcases zlab_cases (Z := Z) (Q := Q) (e := x) (by rw [hlx]; exact Nat.succ_ne_zero y) with
        ⟨hxe, hxl, hxZ⟩ | ⟨y', hr⟩
      · rw [zlab_empty hxe hxl hxZ] at hlx
        exact absurd (Nat.succ.inj hlx) hxy
      · rw [zlab_white hQ hP hr] at hlx
        rw [← Nat.succ.inj hlx]
        exact hr
    rcases hQ.swap hZ hroot with ⟨Q', _, hQ', hP', hk'⟩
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
      rcases ht with ⟨hy1b, hy1Z, hy1e, hcov⟩
      have hy1l := SgoLife.mem_allIdx.mp hy1b
      have hy1y : y1 ≠ y := by
        intro h
        rw [h, hyw] at hy1e
        exact absurd hy1e (by simp)
      have hy1x : y1 ≠ x := by
        intro h
        rcases hcov y1 (zlab_empty hy1e hy1l hy1Z) with ⟨g, hg, hadj⟩
        exact hxn ⟨g, (hcomp g).mp hg, h ▸ hadj⟩
      have hy1Q : kindAt Q y1 = none := by
        rw [← hsame y1 hy1y hy1x]
        exact hy1e
      refine ⟨hy1b, hy1Z, hy1Q, fun e he => ?_⟩
      have hl' : zlab Z Q' e = y1 + 1 := by
        rcases zlab_cases (Z := Z) (Q := Q) (e := e) (by rw [he]; exact Nat.succ_ne_zero y1) with
          ⟨hee, hel, heZ⟩ | ⟨y'', hr⟩
        · rw [zlab_empty hee hel heZ] at he
          have hey : e = y1 := Nat.succ.inj he
          rw [hey]
          exact zlab_empty hy1e hy1l hy1Z
        · rw [zlab_white hQ hP hr] at he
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
              rcases hr with ⟨_, hb1, hZ1, he1, g, hg, hadj⟩
              have hrx : ZRoot Z Q x y1 := ⟨hx, hb1, hZ1, he1, g, (heq g).mpr hg, hadj⟩
              exact hy1y (hQ.root_unique hP hroot hrx)
            rw [hsame q hqy hqx]
            exact hqw
          rcases hr with ⟨_, _, _, _, g, hg, hadj⟩
          have hew' : kindAt Q' e = some .w := hkeep e (componentD_mem_self Q e .w hew)
          have hg' : g ∈ componentD Q' e :=
            (componentD_mem_iff Q' e .w hew' g).mpr
              (conn_keep_w hew hkeep ((componentD_mem_iff Q e .w hew g).mp hg))
          exact zlab_white hQ' hP'.pos ⟨hew', hy1b, hy1Z, hy1e, g, hg', hadj⟩
      rcases hcov e hl' with ⟨g, hg, hadj⟩
      exact ⟨g, (hcomp g).mp hg, hadj⟩

theorem ZMin.two_thin_aux : ∀ (k : Nat) (Q : Display n), ZMin Z Q → ZPos Z Q → ∀ p,
    kindAt Q p = some .b → nlib Q p ≤ k →
    ∃ y1 y2, y1 ≠ y2 ∧ ZThin Z Q p y1 ∧ ZThin Z Q p y2 := by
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
theorem ZMin.two_thin {Q : Display n} (hQ : ZMin Z Q) (hP : ZPos Z Q) {p : Nat}
    (hp : kindAt Q p = some .b) :
    ∃ y1 y2, y1 ≠ y2 ∧ ZThin Z Q p y1 ∧ ZThin Z Q p y2 :=
  ZMin.two_thin_aux (nlib Q p) Q hQ hP p hp (Nat.le_refl _)


/-! ### A minimal position is alive -/

/-- **A minimal position is alive.** Its black stones, with the regions as holes, satisfy the
    conditions of SgoLife. -/
theorem ZMin.alive {Q : Display n} (hQ : ZMin Z Q) (hZ : ZPos Z Q) :
    SgoLife.Alive Q (fun p => kindAt Q p == some .b) (zlab Z Q) := by
  have hP := hZ.pos
  have hF : ∀ {i : Nat}, (kindAt Q i == some DKind.b) = true → kindAt Q i = some .b :=
    fun h => beq_iff_eq.mp h
  have hcl : ∀ i, kindAt Q i ≠ some .r := hP.classical
  -- a neighbor of a labelled point is black or has the same label
  have hnb : ∀ e q, zlab Z Q e ≠ 0 → q ∈ allIdx n → adjI n q e = true →
      (kindAt Q q == some DKind.b) = true ∨ zlab Z Q q = zlab Z Q e := by
    intro e q he hq hadj
    cases hkq : kindAt Q q with
    | none =>
      right
      rcases zlab_cases he with ⟨hee, hel, heZ⟩ | ⟨y, hr⟩
      · exact absurd hkq (hQ.nb_occ hP heZ hel hee hq hadj)
      · have hew := hr.1
        rcases hr with ⟨_, hyb, hyZ, hye, g, hg, hadjg⟩
        have heb := board_of_kind hP.wfd hew
        have hgb := componentD_board heb hew hg
        have hgk := componentD_kind Q e .w hew g hg
        have heq := componentD_eq_mem Q e g .w heb hew hg
        have hqy : q = y := hQ.only_lib hP hyZ (SgoLife.mem_allIdx.mp hyb) hye hgb hgk
          (adjI_symm hadjg) hq ((heq e).mpr (componentD_mem_self Q e .w hew)) hadj hkq
        rw [zlab_white hQ hP ⟨hew, hyb, hyZ, hye, g, hg, hadjg⟩, hqy,
          zlab_empty hye (SgoLife.mem_allIdx.mp hyb) hyZ]
    | some k =>
      cases k with
      | b =>
        left
        rfl
      | r => exact absurd hkq (hcl q)
      | w =>
        right
        rcases zlab_cases he with ⟨hee, hel, heZ⟩ | ⟨y, hr⟩
        · have heb := SgoLife.mem_allIdx.mpr hel
          have hrq : ZRoot Z Q q e :=
            ⟨hkq, heb, heZ, hee, q, componentD_mem_self Q q .w hkq, adjI_symm hadj⟩
          rw [zlab_white hQ hP hrq, zlab_empty hee hel heZ]
        · have hew := hr.1
          have heb := board_of_kind hP.wfd hew
          have hqe : q ∈ componentD Q e :=
            componentD_maximal Q e .w hew q hq hkq e (componentD_mem_self Q e .w hew) hadj
          have heq := componentD_eq_mem Q e q .w heb hew hqe
          rcases hr with ⟨_, hyb, hyZ, hye, g, hg, hadj'⟩
          have hrq : ZRoot Z Q q y := ⟨hkq, hyb, hyZ, hye, g, (heq g).mpr hg, hadj'⟩
          rw [zlab_white hQ hP hrq, zlab_white hQ hP ⟨hew, hyb, hyZ, hye, g, hg, hadj'⟩]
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
    rcases zlab_cases he with ⟨_, hel, _⟩ | ⟨y, hr⟩
    · exact SgoLife.mem_allIdx.mpr hel
    · exact board_of_kind hP.wfd hr.1
  · intro e he
    show (kindAt Q e == some DKind.b) = false
    rcases zlab_cases he with ⟨hee, _, _⟩ | ⟨y, hr⟩
    · rw [hee]
      rfl
    · rw [hr.1]
      rfl
  · intro e q he hq hadj
    exact hnb e q he hq hadj
  · intro i _ hk
    rcases hQ.two_thin hZ hk with ⟨y1, y2, hne, h1, h2⟩
    exact ⟨y1 + 1, y2 + 1, Nat.succ_ne_zero y1, Nat.succ_ne_zero y2,
      fun h => hne (Nat.succ.inj h),
      ⟨y1, zlab_empty h1.2.2.1 (SgoLife.mem_allIdx.mp h1.1) h1.2.1⟩,
      ⟨y2, zlab_empty h2.2.2.1 (SgoLife.mem_allIdx.mp h2.1) h2.2.1⟩, h1.2.2.2, h2.2.2.2⟩
  · intro i _ hk
    exact absurd hk (hcl i)
  · intro e he
    rcases zlab_cases he with ⟨hee, _, _⟩ | ⟨y, hr⟩
    · exact Or.inl hee
    · exact Or.inr hr.1
  · intro e he
    rcases zlab_cases he with ⟨hee, _, _⟩ | ⟨y, hr⟩
    · exact ⟨e, rfl, hee⟩
    · exact ⟨y, by rw [zlab_white hQ hP hr,
        zlab_empty hr.2.2.2.1 (SgoLife.mem_allIdx.mp hr.2.1) hr.2.2.1], hr.2.2.2.1⟩

/-! ### Back to the first position -/

theorem ZReach.black_sub {A Q : Display n} (h : ZReach Z A Q) (hA : Pos A) :
    ∀ z, kindAt Q z = some .b → kindAt A z = some .b :=
  h.reach.black_sub hA

theorem ZReach.black_adj {A Q : Display n} (h : ZReach Z A Q) (hA : Pos A) :
    ∀ s e, kindAt Q s = some .b → kindAt A e = some .b → adjI n e s = true →
      kindAt Q e = some .b :=
  h.reach.black_adj hA

open Classical in
/-- The labels kept on the first position A: those of the regions of Q
    that hold no black stone of A. -/
noncomputable def zlabA (Z : Nat → Prop) (A Q : Display n) (e : Nat) : Nat :=
  if ∃ e', zlab Z Q e' = zlab Z Q e ∧ kindAt A e' = some .b then 0 else zlab Z Q e

theorem zlabA_eq {A Q : Display n} {e : Nat}
    (h : ∀ e', zlab Z Q e' = zlab Z Q e → kindAt A e' ≠ some .b) :
    zlabA Z A Q e = zlab Z Q e := by
  unfold zlabA
  rw [if_neg (fun ⟨e', h1, h2⟩ => h e' h1 h2)]

theorem zlabA_ne {A Q : Display n} {e : Nat} (h : zlabA Z A Q e ≠ 0) :
    (∀ e', zlab Z Q e' = zlab Z Q e → kindAt A e' ≠ some .b) ∧ zlabA Z A Q e = zlab Z Q e := by
  unfold zlabA at h ⊢
  by_cases hc : ∃ e', zlab Z Q e' = zlab Z Q e ∧ kindAt A e' = some .b
  · rw [if_pos hc] at h
    exact absurd rfl h
  · rw [if_neg hc]
    exact ⟨fun e' h1 h2 => hc ⟨e', h1, h2⟩, rfl⟩

/-- **The converse.** From a position A, White alone can reach a
    position Q whose black stones form an alive set of A. So every black
    stone of A lies in an alive set or is captured by White alone, and
    he captures all the others together. -/
theorem zconverse {A : Display n} (hA : ZPos Z A) :
    ∃ Q, ZReach Z A Q ∧
      SgoLife.Alive A (fun p => kindAt Q p == some .b) (zlabA Z A Q) ∧
      (∀ e, zlabA Z A Q e ≠ 0 → Z e) := by
  rcases zexists_min (Z := Z) A with ⟨Q, hreach, hQ⟩
  have hZQ := hreach.zpos hA
  have hP := hZQ.pos
  have hal := hQ.alive hZQ
  have hsub := hreach.black_sub hA.pos
  have hadjB := hreach.black_adj hA.pos
  have hcl : ∀ i, kindAt A i ≠ some .r := hA.pos.classical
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
  have hclean : ∀ i y, kindAt Q i = some .b → ZThin Z Q i y →
      ∀ e', zlab Z Q e' = y + 1 → kindAt A e' ≠ some .b := by
    intro i y hi ht e' he' hb
    rcases ht.2.2.2 e' he' with ⟨g, hg, hadj⟩
    have hgQ := componentD_kind Q i .b hi g hg
    have h1 := hadjB g e' hgQ hb hadj
    rcases hal.kinds e' (by rw [he']; exact Nat.succ_ne_zero y) with h2 | h2
    · rw [h2] at h1
      exact absurd h1 (by simp)
    · rw [h2] at h1
      exact absurd h1 (by decide)
  refine ⟨Q, hreach, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact hal.pre.board
  · intro i hi
    exact Or.inl (hsub i (hF hi))
  · intro i j _ hk _ _ _
    exact absurd hk (hcl i)
  · intro i j _ hk _ _ _
    exact absurd hk (hcl i)
  · intro e he
    exact hal.pre.holeB e (by rw [← (zlabA_ne he).2]; exact he)
  · intro e he
    exact hal.pre.holeOut e (by rw [← (zlabA_ne he).2]; exact he)
  · intro e q he hq hadj
    have hne := zlabA_ne he
    have he' : zlab Z Q e ≠ 0 := by
      rw [← hne.2]
      exact he
    rcases hal.pre.holeNb e q he' hq hadj with h | h
    · exact Or.inl h
    · right
      rw [hne.2, zlabA_eq (Z := Z) (A := A) (Q := Q) (e := q)
        (fun e' h1 => hne.1 e' (h1.trans h)), h]
  · intro i hi _
    have hiQ := hF hi
    rcases hQ.two_thin hZQ hiQ with ⟨y1, y2, hne, h1, h2⟩
    have key : ∀ y, ZThin Z Q i y → (∃ e, zlabA Z A Q e = y + 1) ∧
        ∀ e, zlabA Z A Q e = y + 1 → ∃ p, p ∈ componentD A i ∧ adjI n e p = true := by
      intro y ht
      have hly : zlab Z Q y = y + 1 := zlab_empty ht.2.2.1 (SgoLife.mem_allIdx.mp ht.1) ht.2.1
      refine ⟨⟨y, ?_⟩, ?_⟩
      · rw [zlabA_eq (Z := Z) (A := A) (Q := Q) (e := y)
          (fun e' h1 => hclean i y hiQ ht e' (h1.trans hly)), hly]
      · intro e he
        have hne' := zlabA_ne (Z := Z) (A := A) (Q := Q) (e := e)
          (by rw [he]; exact Nat.succ_ne_zero y)
        rcases ht.2.2.2 e (by rw [← hne'.2]; exact he) with ⟨g, hg, hadj⟩
        exact ⟨g, hcomp i hiQ g hg, hadj⟩
    exact ⟨y1 + 1, y2 + 1, Nat.succ_ne_zero y1, Nat.succ_ne_zero y2,
      fun h => hne (Nat.succ.inj h),
      (key y1 h1).1, (key y2 h2).1, (key y1 h1).2, (key y2 h2).2⟩
  · intro i _ hk
    exact absurd hk (hcl i)
  · intro e he
    have hne := zlabA_ne he
    cases hk : kindAt A e with
    | none => exact Or.inl rfl
    | some k =>
      cases k with
      | w => exact Or.inr rfl
      | b => exact absurd hk (hne.1 e rfl)
      | r => exact absurd hk (hcl e)
  · -- a kept region has an empty point on A: A is legal
    intro e he
    have hne := zlabA_ne he
    have he' : zlab Z Q e ≠ 0 := by
      rw [← hne.2]
      exact he
    apply Classical.byContradiction
    intro hno
    have hw : ∀ z, zlab Z Q z = zlab Z Q e → kindAt A z = some .w := by
      intro z hz
      cases hk : kindAt A z with
      | none =>
        exfalso
        exact hno ⟨z, by rw [zlabA_eq (Z := Z) (A := A) (Q := Q) (e := z)
          (fun e' h1 => hne.1 e' (h1.trans hz)), hz, hne.2], hk⟩
      | some k =>
        cases k with
        | w => rfl
        | b => exact absurd hk (hne.1 z hz)
        | r => exact absurd hk (hcl z)
    have hew := hw e rfl
    have hin : ∀ q, ConnK A .w e q → zlab Z Q q = zlab Z Q e := by
      intro q hc
      induction hc with
      | refl => rfl
      | step _ hqi hqk hadj ih =>
        rcases hal.pre.holeNb _ _ (by rw [ih]; exact he') hqi hadj with h | h
        · have h1 := hsub _ (hF h)
          rw [hqk] at h1
          exact absurd h1 (by decide)
        · exact h.trans ih
    rcases (noLibD_eq_false_iff A _).mp (hA.pos.legal e (occD_of_kind hew)) with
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

  · intro e he
    exact hQ.lab_in hZQ (by rw [← (zlabA_ne he).2]; exact he)

/-- Every black stone of a position with a zone lies in an alive set with holes in Z, or White,
    moving in Z, reaches a position in which it is no longer a black stone. -/
theorem zsafe_or_captured {A : Display n} (hA : ZPos Z A) (p : Nat) :
    (∃ F H, SgoLife.Alive A F H ∧ F p = true ∧ (∀ e, H e ≠ 0 → Z e)) ∨
    (∃ Q, ZReach Z A Q ∧ kindAt Q p ≠ some .b) := by
  rcases zconverse hA with ⟨Q, hr, hal, hz⟩
  by_cases hp : kindAt Q p = some .b
  · refine Or.inl ⟨_, _, hal, ?_, hz⟩
    show (kindAt Q p == some DKind.b) = true
    rw [hp]
    rfl
  · exact Or.inr ⟨Q, hr, hp⟩

/-- A run of White in Z is a list of moves in Z. -/
theorem ZReach.run {A Q : Display n} (h : ZReach Z A Q) :
    ∃ is : List Nat, (∀ i, i ∈ is → Z i ∧ i < n*n) ∧ soloRun A is = some Q := by
  induction h with
  | refl => exact ⟨[], fun _ h => absurd h (List.not_mem_nil _), rfl⟩
  | step _ hs ih =>
    rcases ih with ⟨is, hb, hrun⟩
    rcases hs with ⟨i, hiZ, hi, hm⟩
    refine ⟨is ++ [i], ?_, ?_⟩
    · intro j hj
      rcases List.mem_append.mp hj with h | h
      · exact hb j h
      · rw [List.mem_singleton.mp h]
        exact ⟨hiZ, hi⟩
    · rw [soloRun_append, hrun]
      exact hm


end

end SgoSoloZ
