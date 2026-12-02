/- SgoZoneRun.lean — White's runs inside a sealed clean zone are local.

   Part of the clean-zone proof of the checkmate count (PLAN_MATEZ.md,
   steps 2 and 4). Z is a set of intersections. `Wall X Z`: every
   neighbor of Z outside Z is a white stone whose chain has an empty
   neighbor outside Z. `ZInv X t`: the setting of a run (well formed,
   stamps below t, Z clean, the wall).

   `zrun_agree`: two displays with the setting that agree on Z stay in
   agreement on Z through any run of White with every move in Z, Black
   passing; a run legal on one is legal on the other. Outside Z they may
   differ in anything: q-stones, standoffs, other stones.

   The proof: a chain of a stone of Z either stays in Z, and is then the
   same chain on both displays with the same liberties, or it leaves Z
   through a wall stone, and then it has a liberty on both
   (`conn_transfer`, `exits_iff`, `comp_iff`, `noLib_agree`). So the first
   round removes the same stones of Z on both (`removed_iff`, with
   SgoZoneTurn.ZoneMove.round_get), and the rest of the turn changes
   nothing in Z (ZoneMove.resolve). The wall stays: its chains keep their
   stones and a liberty outside Z (SgoZoneTurn.stages_clean on the chain
   and the liberty).
-/
import SgoZoneTurn

open SgoGo SgoDisplay SgoInv SgoLife SgoZone

namespace SgoZoneRun

variable {n : Nat}

/-- Neighbors of Z outside Z are white. -/
def Seal (X : Display n) (Z : Nat → Prop) : Prop :=
  ∀ u v, Z u → v ∈ allIdx n → adjI n v u = true → ¬ Z v → kindAt X v = some .w

/-- Neighbors of Z outside Z are white stones whose chain has an empty neighbor outside Z. -/
def Wall (X : Display n) (Z : Nat → Prop) : Prop :=
  ∀ u v, Z u → v ∈ allIdx n → adjI n v u = true → ¬ Z v →
    kindAt X v = some .w ∧
    ∃ q, ¬ Z q ∧ q ∈ allIdx n ∧ occD X q = false ∧ ∃ r, r ∈ componentD X v ∧ adjI n q r = true

/-- X and Y have the same kinds on Z. -/
def AgreeZ (X Y : Display n) (Z : Nat → Prop) : Prop := ∀ x, Z x → kindAt X x = kindAt Y x

/-- The chain of i leaves Z. -/
def Exits (X : Display n) (Z : Nat → Prop) (i : Nat) : Prop := ∃ v, ¬ Z v ∧ v ∈ componentD X i

theorem Wall.seal {X : Display n} {Z : Nat → Prop} (h : Wall X Z) : Seal X Z :=
  fun u v hu hvb hadj hv => (h u v hu hvb hadj hv).1

theorem AgreeZ.symm {X Y : Display n} {Z : Nat → Prop} (h : AgreeZ X Y Z) : AgreeZ Y X Z :=
  fun x hx => (h x hx).symm

theorem occ_eq_of_kind {X Y : Display n} {q : Nat} (h : kindAt X q = kindAt Y q) :
    occD X q = occD Y q := by
  cases hk : kindAt X q with
  | none =>
    rw [hk] at h
    rw [occ_false_of_kind hk, occ_false_of_kind h.symm]
  | some k =>
    rw [hk] at h
    rw [occD_of_kind hk, occD_of_kind h.symm]

/-! ### Chains seen from Z -/

section
variable {X Y : Display n} {Z : Nat → Prop}

/-- A path of kind k from a point of Z on X is a path on Y, or it leaves Z through a neighbor of
    Z, which is white, and the path to there is a path on Y. -/
theorem conn_transfer (hag : AgreeZ X Y Z) (hsX : Seal X Z) (hsY : Seal Y Z)
    {k : DKind} {i q : Nat} (hi : Z i) (h : ConnK X k i q) :
    (ConnK Y k i q ∧ Z q) ∨
    ∃ u v, Z u ∧ ¬ Z v ∧ v ∈ allIdx n ∧ adjI n v u = true ∧ k = .w ∧ ConnK Y k i v := by
  induction h with
  | refl => exact Or.inl ⟨ConnK.refl, hi⟩
  | @step j q _ hqb hqk hadj ih =>
    rcases ih with ⟨hc, hj⟩ | hex
    · by_cases hq : Z q
      · exact Or.inl ⟨ConnK.step hc hqb (by rw [← hag q hq]; exact hqk) hadj, hq⟩
      · have hw := hsX j q hj hqb hadj hq
        rw [hw] at hqk
        have hkw : k = .w := (Option.some.inj hqk).symm
        refine Or.inr ⟨j, q, hj, hq, hqb, hadj, hkw, ?_⟩
        exact ConnK.step hc hqb (by rw [hsY j q hj hqb hadj hq, hkw]) hadj
    · exact Or.inr hex

/-- The first exit: a chain that leaves Z contains a neighbor of Z outside Z. -/
theorem first_exit (hsX : Seal X Z) {i : Nat} (hi : Z i) {k : DKind} (hk : kindAt X i = some k)
    (hex : Exits X Z i) :
    ∃ u v, Z u ∧ ¬ Z v ∧ v ∈ allIdx n ∧ adjI n v u = true ∧ k = .w ∧ v ∈ componentD X i := by
  rcases hex with ⟨v, hv, hvc⟩
  rcases conn_transfer (Y := X) (fun _ _ => rfl) hsX hsX hi
      ((componentD_mem_iff X i k hk v).mp hvc) with ⟨_, hz⟩ | ⟨u, v', hu, hv', hvb, hadj, hkw, hc⟩
  · exact absurd hz hv
  · exact ⟨u, v', hu, hv', hvb, hadj, hkw, (componentD_mem_iff X i k hk v').mpr hc⟩

/-- A chain of a black stone of Z stays in Z. -/
theorem black_stays (hsX : Seal X Z) {i : Nat} (hi : Z i) (hk : kindAt X i = some .b) :
    ¬ Exits X Z i := by
  intro hex
  rcases first_exit hsX hi hk hex with ⟨_, _, _, _, _, _, hkw, _⟩
  exact absurd hkw (by decide)

/-- The chain of a stone of Z leaves Z on X exactly when it leaves Z on Y. -/
theorem exits_iff (hag : AgreeZ X Y Z) (hsX : Seal X Z) (hsY : Seal Y Z)
    {i : Nat} (hi : Z i) {k : DKind} (hk : kindAt X i = some k) :
    Exits X Z i ↔ Exits Y Z i := by
  have hkY : kindAt Y i = some k := by rw [← hag i hi]; exact hk
  have one : ∀ {X Y : Display n}, AgreeZ X Y Z → Seal X Z → Seal Y Z →
      kindAt X i = some k → kindAt Y i = some k → Exits X Z i → Exits Y Z i := by
    intro X Y hag hsX hsY hk hkY hex
    rcases hex with ⟨v, hv, hvc⟩
    rcases conn_transfer hag hsX hsY hi ((componentD_mem_iff X i k hk v).mp hvc) with
      ⟨_, hz⟩ | ⟨_, v', _, hv', _, _, _, hc⟩
    · exact absurd hz hv
    · exact ⟨v', hv', (componentD_mem_iff Y i k hkY v').mpr hc⟩
  exact ⟨one hag hsX hsY hk hkY, one hag.symm hsY hsX hkY hk⟩

/-- A chain of a stone of Z that stays in Z is the same chain on X and on Y. -/
theorem comp_iff (hag : AgreeZ X Y Z) (hsX : Seal X Z) (hsY : Seal Y Z)
    {i : Nat} (hi : Z i) {k : DKind} (hk : kindAt X i = some k) (hno : ¬ Exits X Z i) :
    ∀ q, q ∈ componentD X i ↔ q ∈ componentD Y i := by
  have hkY : kindAt Y i = some k := by rw [← hag i hi]; exact hk
  have hnoY : ¬ Exits Y Z i := fun h => hno ((exits_iff hag hsX hsY hi hk).mpr h)
  intro q
  constructor
  · intro hq
    rcases conn_transfer hag hsX hsY hi ((componentD_mem_iff X i k hk q).mp hq) with
      ⟨hc, _⟩ | ⟨_, v, _, hv, _, _, _, hc⟩
    · exact (componentD_mem_iff Y i k hkY q).mpr hc
    · exact absurd ⟨v, hv, (componentD_mem_iff Y i k hkY v).mpr hc⟩ hnoY
  · intro hq
    rcases conn_transfer hag.symm hsY hsX hi ((componentD_mem_iff Y i k hkY q).mp hq) with
      ⟨hc, _⟩ | ⟨_, v, _, hv, _, _, _, hc⟩
    · exact (componentD_mem_iff X i k hk q).mpr hc
    · exact absurd ⟨v, hv, (componentD_mem_iff X i k hk v).mpr hc⟩ hno

/-- A chain that stays in Z lies in Z. -/
theorem comp_in (hno : ¬ Exits X Z i) {q : Nat} (hq : q ∈ componentD X i) : Z q :=
  Classical.byContradiction fun hz => hno ⟨q, hz, hq⟩

/-- A list of points of Z has a liberty on X exactly when it has one on Y. -/
theorem noLib_agree (hag : AgreeZ X Y Z) (hsX : Seal X Z) (hsY : Seal Y Z)
    {l : List Nat} (hl : ∀ r, r ∈ l → Z r) : noLibD X l = noLibD Y l := by
  have one : ∀ {X Y : Display n}, AgreeZ X Y Z → Seal X Z →
      noLibD X l = false → noLibD Y l = false := by
    intro X Y hag hsX h
    rcases (noLibD_eq_false_iff X l).mp h with ⟨q, hqb, hocc, r, hr, hadj⟩
    have hq : Z q := by
      apply Classical.byContradiction
      intro hq
      have hw := hsX r q (hl r hr) hqb hadj hq
      rw [occD_of_kind hw] at hocc
      exact Bool.noConfusion hocc
    exact (noLibD_eq_false_iff Y l).mpr
      ⟨q, hqb, by rw [← occ_eq_of_kind (hag q hq)]; exact hocc, r, hr, hadj⟩
  cases hY : noLibD Y l with
  | false => exact one hag.symm hsY hY
  | true =>
    cases hX : noLibD X l with
    | false => rw [one hag hsX hX] at hY; exact absurd hY (by simp)
    | true => rfl

end

/-! ### One move of White in Z -/

/-- The setting of a run: well formed, stamps below t, Z clean, the wall. -/
structure ZInv (X : Display n) (Z : Nat → Prop) (t : Nat) : Prop where
  wf : WFD X
  ht : 1 ≤ t
  st : StampsBelow X t
  clean : CleanZ X Z
  wall : Wall X Z

theorem ZInv.zoneMove {X : Display n} {Z : Nat → Prop} {t : Nat} (h : ZInv X Z t)
    (hZb : ∀ x, Z x → x ∈ allIdx n) {i : Nat} (hi : Z i) (he : kindAt X i = none) :
    ZoneMove X Z t .w i where
  wf := h.wf
  ht := h.ht
  st := h.st
  zb := hZb
  clean := h.clean
  wall := fun u v hu hvb hadj hv => by
    rcases h.wall u v hu hvb hadj hv with ⟨hw, hq⟩
    exact ⟨Or.inr hw, hq⟩
  cr := by decide
  iz := hi
  ie := he

section
variable {X Y : Display n} {Z : Nat → Prop} {t t' i : Nat}

theorem placed_agree (hX : WFD X) (hY : WFD Y) (hil : i < n*n) (hag : AgreeZ X Y Z) (c : DKind) :
    AgreeZ (placedT X t c i) (placedT Y t' c i) Z := by
  intro x hx
  by_cases hxi : x = i
  · rw [hxi, pT_kind_self X t c i hX hil, pT_kind_self Y t' c i hY hil]
  · rw [pT_kind_ne X t c i x hxi, pT_kind_ne Y t' c i x hxi]
    exact hag x hx

theorem placed_seal (hs : Seal X Z) (hi : Z i) (c : DKind) : Seal (placedT X t c i) Z := by
  intro u v hu hvb hadj hv
  have hvi : v ≠ i := fun h => hv (h ▸ hi)
  rw [pT_kind_ne X t c i v hvi]
  exact hs u v hu hvb hadj hv

/-- After White's stone at i, a chain through a wall stone has a liberty outside Z. -/
theorem placed_wall_lib (hw : Wall X Z) (hi : Z i) (he : kindAt X i = none)
    {u v : Nat} (hu : Z u) (hvb : v ∈ allIdx n) (hadj : adjI n v u = true) (hv : ¬ Z v)
    {x : Nat} (hx : v ∈ componentD (placedT X t .w i) x) (hxb : x ∈ allIdx n)
    (hxk : kindAt (placedT X t .w i) x = some .w) :
    noLibD (placedT X t .w i) (componentD (placedT X t .w i) x) = false := by
  rcases hw u v hu hvb hadj hv with ⟨hvw, q, hq, hqb, hqe, r, hr, hqr⟩
  have hvi : v ≠ i := fun h => hv (h ▸ hi)
  have hvP : kindAt (placedT X t .w i) v = some .w := by rw [pT_kind_ne X t .w i v hvi]; exact hvw
  have hsub : ∀ m, m ∈ componentD X v → m ∈ componentD (placedT X t .w i) v :=
    componentD_transport_rel X _ .w v hvw (fun m hm => by
      have hmk := componentD_kind X v .w hvw m hm
      have hmi : m ≠ i := by intro h; rw [h, he] at hmk; exact absurd hmk (by simp)
      rw [pT_kind_ne X t .w i m hmi]; exact hmk)
  have heq := componentD_eq_mem _ x v .w hxb hxk hx
  have hqi : q ≠ i := fun h => hq (h ▸ hi)
  exact (noLibD_eq_false_iff _ _).mpr
    ⟨q, hqb, by rw [pT_occ_ne X t .w i q hqi]; exact hqe, r, (heq r).mp (hsub r hr), hqr⟩

/-- The chain of White's new stone, if it leaves Z, has a liberty. -/
theorem own_exit_lib (hX : WFD X) (hw : Wall X Z) (hZb : ∀ x, Z x → x ∈ allIdx n) (hi : Z i)
    (he : kindAt X i = none) (hex : Exits (placedT X t .w i) Z i) :
    noLibD (placedT X t .w i) (componentD (placedT X t .w i) i) = false := by
  have hPi : kindAt (placedT X t .w i) i = some .w :=
    pT_kind_self X t .w i hX (mem_allIdx.mp (hZb i hi))
  rcases first_exit (placed_seal hw.seal hi .w) hi hPi hex with
    ⟨u, v, hu, hv, hvb, hadj, _, hvc⟩
  exact placed_wall_lib hw hi he hu hvb hadj hv hvc (hZb i hi) hPi

/-- **The first round removes the same stones of Z on both displays.** -/
theorem removed_iff (hX : WFD X) (hY : WFD Y) (hwX : Wall X Z) (hwY : Wall Y Z)
    (hag : AgreeZ X Y Z)
    (hZb : ∀ x, Z x → x ∈ allIdx n) (hi : Z i) (heX : kindAt X i = none)
    {x : Nat} (hx : Z x) :
    Removed (placedT X t .w i) .w i x ↔ Removed (placedT Y t' .w i) .w i x := by
  have hil : i < n*n := mem_allIdx.mp (hZb i hi)
  have hagP : AgreeZ (placedT X t .w i) (placedT Y t' .w i) Z := placed_agree hX hY hil hag .w
  have hsX := placed_seal (t := t) hwX.seal hi .w
  have hsY := placed_seal (t := t') hwY.seal hi .w
  have heY : kindAt Y i = none := by rw [← hag i hi]; exact heX
  have hPi : kindAt (placedT X t .w i) i = some .w := pT_kind_self X t .w i hX hil
  -- black chains of Z: the same chain, the same liberties
  have hblack : ∀ z, Z z → kindAt (placedT X t .w i) z = some .b →
      (∀ q, q ∈ componentD (placedT X t .w i) z ↔ q ∈ componentD (placedT Y t' .w i) z) ∧
      noLibD (placedT X t .w i) (componentD (placedT X t .w i) z) =
        noLibD (placedT Y t' .w i) (componentD (placedT Y t' .w i) z) := by
    intro z hz hzk
    have hno := black_stays hsX hz hzk
    have hc := comp_iff hagP hsX hsY hz hzk hno
    refine ⟨hc, ?_⟩
    rw [noLib_agree hagP hsX hsY (fun r hr => comp_in hno hr)]
    exact noLibD_congr _ _ _ hc
  -- DeadAdj, for a chain of i inside Z
  have hdead : ¬ Exits (placedT X t .w i) Z i →
      (DeadAdj (placedT X t .w i) .w i ↔ DeadAdj (placedT Y t' .w i) .w i) := by
    intro hno
    have hc := comp_iff hagP hsX hsY hi hPi hno
    have hnoY : ¬ Exits (placedT Y t' .w i) Z i := fun h =>
      hno ((exits_iff hagP hsX hsY hi hPi).mpr h)
    have one : ∀ {X Y : Display n}, AgreeZ X Y Z → Seal X Z → Seal Y Z →
        (∀ q, q ∈ componentD X i ↔ q ∈ componentD Y i) → ¬ Exits X Z i →
        DeadAdj X .w i → DeadAdj Y .w i := by
      intro X Y hag hsX hsY hc hno hd
      rcases hd with ⟨z, hzb, hzk, hnl, y, hy, hadj⟩
      have hyZ : Z y := comp_in hno hy
      have hz : Z z := by
        apply Classical.byContradiction
        intro hz
        rw [hsX y z hyZ hzb hadj hz] at hzk
        exact absurd hzk (by decide)
      have hzk' : kindAt X z = some .b := hzk
      have hno' := black_stays hsX hz hzk'
      have hcz := comp_iff hag hsX hsY hz hzk' hno'
      refine ⟨z, hzb, by rw [← hag z hz]; exact hzk, ?_, y, (hc y).mp hy, hadj⟩
      rw [← noLibD_congr _ _ _ hcz, ← noLib_agree hag hsX hsY (fun r hr => comp_in hno' hr)]
      exact hnl
    exact ⟨one hagP hsX hsY hc hno,
      one hagP.symm hsY hsX (fun q => (hc q).symm) hnoY⟩
  unfold Removed
  constructor
  · rintro (⟨hk, hnl⟩ | ⟨hxi, hnl, hnd⟩)
    · have hk' : kindAt (placedT X t .w i) x = some .b := hk
      have hb := hblack x hx hk'
      exact Or.inl ⟨by rw [← hagP x hx]; exact hk, by rw [← hb.2]; exact hnl⟩
    · have hno : ¬ Exits (placedT X t .w i) Z i := fun hex => by
        rw [own_exit_lib hX hwX hZb hi heX hex] at hnl; exact absurd hnl (by simp)
      have hc := comp_iff hagP hsX hsY hi hPi hno
      refine Or.inr ⟨(hc x).mp hxi, ?_, fun hd => hnd ((hdead hno).mpr hd)⟩
      rw [← noLibD_congr _ _ _ hc, ← noLib_agree hagP hsX hsY (fun r hr => comp_in hno hr)]
      exact hnl
  · rintro (⟨hk, hnl⟩ | ⟨hxi, hnl, hnd⟩)
    · have hk' : kindAt (placedT X t .w i) x = some .b := by rw [hagP x hx]; exact hk
      have hb := hblack x hx hk'
      exact Or.inl ⟨hk', by rw [hb.2]; exact hnl⟩
    · have hnoY : ¬ Exits (placedT Y t' .w i) Z i := fun hex => by
        rw [own_exit_lib hY hwY hZb hi heY hex] at hnl; exact absurd hnl (by simp)
      have hno : ¬ Exits (placedT X t .w i) Z i := fun h =>
        hnoY ((exits_iff hagP hsX hsY hi hPi).mp h)
      have hc := comp_iff hagP hsX hsY hi hPi hno
      refine Or.inr ⟨(hc x).mpr hxi, ?_, fun hd => hnd ((hdead hno).mp hd)⟩
      rw [noLibD_congr _ _ _ hc, noLib_agree hagP hsX hsY (fun r hr => (comp_in hno ((hc r).mpr hr)))]
      exact hnl

end

/-! ### The whole turn -/

section
variable {X Y : Display n} {Z : Nat → Prop} {t t' i : Nat}

open Classical in
/-- White's move at i in Z, Black passing: on Z, the first round's removals and nothing else. -/
theorem turn_kind (h : ZoneMove X Z t .w i) {x : Nat} (hx : Z x) :
    kindAt (resolveTurn X t none (some i)) x =
      if Removed (placedT X t .w i) .w i x then none else kindAt (placedT X t .w i) x := by
  unfold kindAt
  rw [h.resolve_w.1 x hx, h.round_get hx]
  by_cases hR : Removed (placedT X t .w i) .w i x
  · rw [if_pos hR, if_pos hR]; rfl
  · rw [if_neg hR, if_neg hR]

/-- **Agreement on Z survives a move of White in Z.** -/
theorem turn_agree (hX : ZInv X Z t) (hY : ZInv Y Z t') (hag : AgreeZ X Y Z)
    (hZb : ∀ x, Z x → x ∈ allIdx n) (hi : Z i) (he : kindAt X i = none) :
    AgreeZ (resolveTurn X t none (some i)) (resolveTurn Y t' none (some i)) Z := by
  intro x hx
  have heY : kindAt Y i = none := by rw [← hag i hi]; exact he
  rw [turn_kind (hX.zoneMove hZb hi he) hx, turn_kind (hY.zoneMove hZb hi heY) hx]
  have hiff := removed_iff (t := t) (t' := t') hX.wf hY.wf hX.wall hY.wall hag hZb hi he hx
  by_cases hR : Removed (placedT X t .w i) .w i x
  · rw [if_pos hR, if_pos (hiff.mp hR)]
  · rw [if_neg hR, if_neg (fun h => hR (hiff.mpr h))]
    exact placed_agree hX.wf hY.wf (mem_allIdx.mp (hZb i hi)) hag .w x hx

/-- **The setting survives a move of White in Z.** The wall chains keep their stones and their
    liberty outside Z: nothing in them is ever captured. -/
theorem ZInv.turn (h : ZInv X Z t) (hZb : ∀ x, Z x → x ∈ allIdx n) (hi : Z i)
    (he : kindAt X i = none) : ZInv (resolveTurn X t none (some i)) Z (t+1) := by
  refine ⟨resolveTurn_wfd X t none (some i) h.wf, by omega,
    resolveTurn_stampsBelow X t none (some i) h.st,
    (h.zoneMove hZb hi he).resolve_w.2, ?_⟩
  intro u v hu hvb hadj hv
  rcases h.wall u v hu hvb hadj hv with ⟨hvw, q, hq, hqb, hqe, r, hr, hqr⟩
  have hvi : v ≠ i := fun h => hv (h ▸ hi)
  have hqi : q ≠ i := fun h => hq (h ▸ hi)
  have hvP : kindAt (placedT X t .w i) v = some .w := by rw [pT_kind_ne X t .w i v hvi]; exact hvw
  have hsub : ∀ m, m ∈ componentD X v → m ∈ componentD (placedT X t .w i) v :=
    componentD_transport_rel X _ .w v hvw (fun m hm => by
      have hmk := componentD_kind X v .w hvw m hm
      have hmi : m ≠ i := by intro h; rw [h, he] at hmk; exact absurd hmk (by simp)
      rw [pT_kind_ne X t .w i m hmi]; exact hmk)
  have hqP : occD (placedT X t .w i) q = false := by rw [pT_occ_ne X t .w i q hqi]; exact hqe
  -- the chain of v on the placed display, with the liberty q, is a clean zone
  let W : Nat → Prop := fun x => x ∈ componentD (placedT X t .w i) v ∨ x = q
  have hWb : ∀ x, W x → x ∈ allIdx n := by
    rintro x (hx | hx)
    · exact componentD_board hvb hvP hx
    · rw [hx]; exact hqb
  have hcW : CleanZ (placedT X t .w i) W := by
    rintro x (hx | hx)
    · have hxk := componentD_kind _ v .w hvP x hx
      refine ⟨by rw [hxk]; decide, fun _ => ?_⟩
      have heq := componentD_eq_mem _ v x .w hvb hvP hx
      exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, hqP, r, (heq r).mpr (hsub r hr), hqr⟩
    · rw [hx]
      refine ⟨by rw [kind_none_of_occ_false hqP]; simp, fun ho => ?_⟩
      rw [hqP] at ho; exact absurd ho (by simp)
  have hst := stages_clean (t+1) hWb hcW t
  have hR : ∀ x, W x → (resolveTurn X t none (some i)).get x = (placedT X t .w i).get x := hst.1
  have hkR : ∀ x, W x → kindAt (resolveTurn X t none (some i)) x = kindAt (placedT X t .w i) x :=
    fun x hx => by unfold kindAt; rw [hR x hx]
  have hvR : kindAt (resolveTurn X t none (some i)) v = some .w := by
    rw [hkR v (Or.inl (componentD_mem_self _ v .w hvP))]; exact hvP
  refine ⟨hvR, q, hq, hqb, by rw [occ_of_get (hR q (Or.inr rfl))]; exact hqP, r, ?_, hqr⟩
  exact componentD_transport_rel _ _ .w v hvP (fun m hm => by
    rw [hkR m (Or.inl hm)]; exact componentD_kind _ v .w hvP m hm) r (hsub r hr)

/-- **White's runs in Z are local.** Two displays with the setting that agree on Z: a run of
    White with every move in Z, Black passing, legal on Y is legal on X, and after it the two
    displays agree on Z. -/
theorem zrun_agree (hZb : ∀ x, Z x → x ∈ allIdx n) :
    ∀ (is : List Nat) (X Y : Display n) (t t' : Nat), (∀ i, i ∈ is → Z i) →
    ZInv X Z t → ZInv Y Z t' → AgreeZ X Y Z → LegalRun Y t' (is.map some) →
    LegalRun X t (is.map some) ∧
    AgreeZ (whiteRun X t (is.map some)) (whiteRun Y t' (is.map some)) Z ∧
    ZInv (whiteRun X t (is.map some)) Z (t + is.length) := by
  intro is
  induction is with
  | nil => intro X Y t t' _ hX _ hag _; exact ⟨trivial, hag, hX⟩
  | cons i is ih =>
    intro X Y t t' hz hX hY hag hL
    have hi := hz i (List.mem_cons_self i is)
    have hL' : (∀ j, some i = some j → j ∈ allIdx n ∧ kindAt Y j = none) ∧
        LegalRun (resolveTurn Y t' none (some i)) (t'+1) (is.map some) := hL
    have heY := (hL'.1 i rfl).2
    have heX : kindAt X i = none := by rw [hag i hi]; exact heY
    have h := ih (resolveTurn X t none (some i)) (resolveTurn Y t' none (some i)) (t+1) (t'+1)
      (fun j hj => hz j (List.mem_cons_of_mem i hj)) (hX.turn hZb hi heX) (hY.turn hZb hi heY)
      (turn_agree hX hY hag hZb hi heX) hL'.2
    refine ⟨⟨?_, h.1⟩, h.2.1, ?_⟩
    · intro j hj
      have hij : i = j := Option.some.inj hj
      rw [← hij]
      exact ⟨hZb i hi, heX⟩
    · have hlen : t + (i :: is).length = t + 1 + is.length := by simp; omega
      rw [hlen]
      exact h.2.2

end

end SgoZoneRun
