/- SgoCluster.lean — a cluster of trapped stones held by one chain of the defender.

   Rule 6.4 of the app, the count sharpened once more. White is the attacker, A an alive set of his,
   S its white stones (`Sw A D`). A cluster K is a set of stones with no liberty (no empty point in K or
   next to it) such that
     - each point next to K is a white stone of A, or a stone of one black chain L that has a liberty
       (L touches q-stones and white stones of K: a black chain of K next to it would be L);
     - each q-stone of K is next to L, and its q-group touches a white stone of A;
     - each white chain of K touches a q-stone of K;
     - on D no chain of K is captured at any reading of the turn.
   `cluster_run`: whatever Black plays alone, a white stone of K stays white, and a q-stone of K stays a
   q-stone or turns white. So the count may take K as it stands.

   The proof. While L stands nothing in K changes. A black chain of K is read through K and the white
   stones of A; a white chain of K through L too, and only while L has a liberty: once L has none,
   Condition 2 of rule 4 holds every white chain of K (it touches a q-stone next to the trapped L), also
   one that touches L itself. So
   no chain of K falls, and no q-stone of K changes. When L is captured, every q-stone of K turns white
   (5.2); with them the white chains of K join the white stones of A, whose chains always keep a
   liberty. From then on nothing takes them: Black cannot capture L himself and surround a white chain
   of K again, since by then it is joined to A.

   Part A generalizes the reading of SgoFrozen to points next to the set of either color.
-/
import SgoFrozen

open SgoGo SgoDisplay SgoInv SgoSwap SgoLife SgoZone SgoZoneRun SgoSolo SgoSoloZ SgoSafeZ SgoMate
  SgoMateZ SgoDeco SgoScore SgoFrozen

namespace SgoCluster

variable {n : Nat}

/-! ### Part A: chains seen from a set whose neighbors are stones -/

section
variable {X Y : Display n} {K : Nat → Prop}

/-- A path of kind k on X from a point of K is a path on Y while it stays in K; when it leaves K, it
    steps from a stone of K of kind k to a point next to K of kind k, and Y has the path up to there. -/
theorem conn_g (hag : GetAgree X Y K) {k : DKind} {i q : Nat} (hi : K i) (hik : kindAt X i = some k)
    (h : ConnK X k i q) :
    (ConnK Y k i q ∧ K q ∧ kindAt X q = some k) ∨
    ∃ u v, K u ∧ ¬ K v ∧ v ∈ allIdx n ∧ adjI n v u = true ∧ kindAt X u = some k ∧
      kindAt X v = some k ∧ ConnK Y k i v := by
  induction h with
  | refl => exact Or.inl ⟨ConnK.refl, hi, hik⟩
  | @step j q _ hqb hqk hadj ih =>
    rcases ih with ⟨hc, hj, hjk⟩ | hex
    · by_cases hq : K q
      · exact Or.inl ⟨ConnK.step hc hqb (by rw [← hag.kind (Or.inl hq)]; exact hqk) hadj, hq, hqk⟩
      · have hbd : Bd n K q := ⟨hq, hqb, j, hj, hadj⟩
        exact Or.inr ⟨j, q, hj, hq, hqb, hadj, hjk, hqk,
          ConnK.step hc hqb (by rw [← hag.kind (Or.inr hbd)]; exact hqk) hadj⟩
    · exact Or.inr hex

/-- The first exit of a chain that leaves K. -/
theorem exit_g {i : Nat} (hi : K i) {k : DKind} (hk : kindAt X i = some k) (hex : Exits X K i) :
    ∃ u v, K u ∧ ¬ K v ∧ v ∈ allIdx n ∧ adjI n v u = true ∧ kindAt X u = some k ∧
      kindAt X v = some k ∧ v ∈ componentD X i := by
  rcases hex with ⟨v, hv, hvc⟩
  rcases conn_g (Y := X) (fun _ _ => rfl) hi hk ((componentD_mem_iff X i k hk v).mp hvc) with
    ⟨_, hz, _⟩ | ⟨u, v', hu, hv', hvb, hadj, huk, hvk, hc⟩
  · exact absurd hz hv
  · exact ⟨u, v', hu, hv', hvb, hadj, huk, hvk, (componentD_mem_iff X i k hk v').mpr hc⟩

theorem exits_g (hag : GetAgree X Y K) {i : Nat} (hi : K i) {k : DKind} (hk : kindAt X i = some k) :
    Exits X K i ↔ Exits Y K i := by
  have hkY : kindAt Y i = some k := by rw [← hag.kind (Or.inl hi)]; exact hk
  have one : ∀ {X Y : Display n}, GetAgree X Y K → kindAt X i = some k → kindAt Y i = some k →
      Exits X K i → Exits Y K i := by
    intro X Y hag hk hkY hex
    rcases hex with ⟨v, hv, hvc⟩
    rcases conn_g hag hi hk ((componentD_mem_iff X i k hk v).mp hvc) with
      ⟨_, hz, _⟩ | ⟨_, v', _, hv', _, _, _, _, hc⟩
    · exact absurd hz hv
    · exact ⟨v', hv', (componentD_mem_iff Y i k hkY v').mpr hc⟩
  exact ⟨one hag hk hkY, one hag.symm hkY hk⟩

theorem comp_g (hag : GetAgree X Y K) {i : Nat} (hi : K i) {k : DKind} (hk : kindAt X i = some k)
    (hno : ¬ Exits X K i) : ∀ q, q ∈ componentD X i ↔ q ∈ componentD Y i := by
  have hkY : kindAt Y i = some k := by rw [← hag.kind (Or.inl hi)]; exact hk
  have hnoY : ¬ Exits Y K i := fun h => hno ((exits_g hag hi hk).mpr h)
  intro q
  constructor
  · intro hq
    rcases conn_g hag hi hk ((componentD_mem_iff X i k hk q).mp hq) with
      ⟨hc, _, _⟩ | ⟨_, v, _, hv, _, _, _, _, hc⟩
    · exact (componentD_mem_iff Y i k hkY q).mpr hc
    · exact absurd ⟨v, hv, (componentD_mem_iff Y i k hkY v).mpr hc⟩ hnoY
  · intro hq
    rcases conn_g hag.symm hi hkY ((componentD_mem_iff Y i k hkY q).mp hq) with
      ⟨hc, _, _⟩ | ⟨_, v, _, hv, _, _, _, _, hc⟩
    · exact (componentD_mem_iff X i k hk q).mpr hc
    · exact absurd ⟨v, hv, (componentD_mem_iff X i k hk v).mpr hc⟩ hno

/-- The points next to K are stones. -/
def OutOcc (X : Display n) (K : Nat → Prop) : Prop :=
  ∀ u v, K u → v ∈ allIdx n → adjI n v u = true → ¬ K v → occD X v = true

theorem noLib_g (hag : GetAgree X Y K) (hoX : OutOcc X K) {l : List Nat} (hl : ∀ r, r ∈ l → K r) :
    noLibD X l = noLibD Y l := by
  have one : ∀ {X Y : Display n}, GetAgree X Y K → OutOcc X K →
      noLibD X l = false → noLibD Y l = false := by
    intro X Y hag hoX h
    rcases (noLibD_eq_false_iff X l).mp h with ⟨q, hqb, hocc, r, hr, hadj⟩
    have hq : K q := by
      apply Classical.byContradiction
      intro hq
      rw [hoX r q (hl r hr) hqb hadj hq] at hocc
      exact Bool.noConfusion hocc
    exact (noLibD_eq_false_iff Y l).mpr
      ⟨q, hqb, by rw [← hag.occ (Or.inl hq)]; exact hocc, r, hr, hadj⟩
  have hoY : OutOcc Y K := fun u v hu hvb hadj hv => by
    rw [← hag.occ (Or.inr ⟨hv, hvb, u, hu, hadj⟩)]; exact hoX u v hu hvb hadj hv
  cases hY : noLibD Y l with
  | false => exact one hag.symm hoY hY
  | true =>
    cases hX : noLibD X l with
    | false => rw [one hag hoX hX] at hY; exact absurd hY (by simp)
    | true => rfl

/-- A chain of kind k that leaves K has a liberty. -/
def ExitLib (X : Display n) (K : Nat → Prop) (k : DKind) : Prop :=
  ∀ u v, K u → v ∈ allIdx n → adjI n v u = true → ¬ K v → kindAt X u = some k →
    kindAt X v = some k → noLibD X (componentD X v) = false

/-- **The chains of K.** Same chain on X and on Y, inside K; or a liberty on both. -/
theorem dich_g (hag : GetAgree X Y K) {k : DKind} (heX : ExitLib X K k) (heY : ExitLib Y K k)
    {z : Nat} (hzb : z ∈ allIdx n) (hz : K z) (hk : kindAt X z = some k) :
    (¬ Exits X K z ∧ ∀ q, q ∈ componentD X z ↔ q ∈ componentD Y z) ∨
    (noLibD X (componentD X z) = false ∧ noLibD Y (componentD Y z) = false) := by
  have hkY : kindAt Y z = some k := by rw [← hag.kind (Or.inl hz)]; exact hk
  by_cases hex : Exits X K z
  · right
    have hexY : Exits Y K z := (exits_g hag hz hk).mp hex
    have one : ∀ {W : Display n}, ExitLib W K k → kindAt W z = some k → Exits W K z →
        noLibD W (componentD W z) = false := by
      intro W he hkW hexW
      rcases exit_g hz hkW hexW with ⟨u, v, hu, hv, hvb, hadj, huk, hvk, hvc⟩
      have h1 := he u v hu hvb hadj hv huk hvk
      rw [noLibD_congr W _ _ (componentD_eq_mem W z v k hzb hkW hvc)] at h1
      exact h1
    exact ⟨one heX hk hex, one heY hkY hexY⟩
  · exact Or.inl ⟨hex, comp_g hag hz hk hex⟩

/-- The points next to K, as a chain of color c reads them: stones; the chains of the other color
    there have a liberty. -/
def OutC (c : DKind) (X : Display n) (K : Nat → Prop) : Prop :=
  ∀ u v, K u → v ∈ allIdx n → adjI n v u = true → ¬ K v →
    (kindAt X v = some .b ∨ kindAt X v = some .w) ∧
    (kindAt X v = some c.opp → noLibD X (componentD X v) = false)

theorem OutC.occ {c : DKind} (h : OutC c X K) : OutOcc X K := fun u v hu hvb hadj hv => by
  rcases (h u v hu hvb hadj hv).1 with hk | hk <;> exact occD_of_kind hk

theorem OutC.exit {c : DKind} (h : OutC c X K) : ExitLib X K c.opp :=
  fun u v hu hvb hadj hv _ hvk => (h u v hu hvb hadj hv).2 hvk

theorem OutC.exit_r {c : DKind} (h : OutC c X K) : ExitLib X K .r := fun u v hu hvb hadj hv _ hvk => by
  rcases (h u v hu hvb hadj hv).1 with hk | hk <;> rw [hk] at hvk <;> exact absurd hvk (by decide)

/-- A point of K or next to it of kind c.opp: its chain is the same on X and Y, inside K, or has a
    liberty on both. -/
theorem zdich {c : DKind} (hag : GetAgree X Y K) (hoX : OutC c X K) (hoY : OutC c Y K) {z : Nat}
    (hzb : z ∈ allIdx n) (hz : K z ∨ Bd n K z) (hk : kindAt X z = some c.opp) :
    (K z ∧ ¬ Exits X K z ∧ ∀ q, q ∈ componentD X z ↔ q ∈ componentD Y z) ∨
    (noLibD X (componentD X z) = false ∧ noLibD Y (componentD Y z) = false) := by
  rcases hz with hz | ⟨hzK, _, u, hu, hadj⟩
  · rcases dich_g hag hoX.exit hoY.exit hzb hz hk with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨hz, h1, h2⟩
    · exact Or.inr h
  · right
    have hkY : kindAt Y z = some c.opp := by
      rw [← hag.kind (Or.inr ⟨hzK, hzb, u, hu, hadj⟩)]; exact hk
    exact ⟨(hoX u z hu hzb hadj hzK).2 hk, (hoY u z hu hzb hadj hzK).2 hkY⟩

theorem trapped_lg (hag : GetAgree X Y K) (hoX : OutOcc X K) {l : List Nat} (hl : ∀ r, r ∈ l → K r)
    (t : Nat) : trappedOnTurn X l t = trappedOnTurn Y l t := by
  unfold trappedOnTurn
  rw [noLib_g hag hoX hl, adj_filter hag hl]
  have h1 : l.map (stampAt X) = l.map (stampAt Y) :=
    List.map_congr_left (fun a ha => hag.stamp (Or.inl (hl a ha)))
  have h2 : (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).map
      (stampAt X)) =
      (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).map
      (stampAt Y)) := by
    apply List.map_congr_left
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hany : l.any (fun q => adjI n a q) = true := by
      have := ha'.2
      simp only [Bool.and_eq_true] at this
      exact this.2
    exact hag.stamp (near hl ha'.1 hany)
  rw [h1, h2]

/-- The liberties and "trapped on turn t" of the chain of z, by the dichotomy. -/
theorem chainvals (hag : GetAgree X Y K) (hoX : OutOcc X K) {z : Nat}
    (h : (¬ Exits X K z ∧ ∀ q, q ∈ componentD X z ↔ q ∈ componentD Y z) ∨
      (noLibD X (componentD X z) = false ∧ noLibD Y (componentD Y z) = false)) (t : Nat) :
    noLibD X (componentD X z) = noLibD Y (componentD Y z) ∧
    trappedOnTurn X (componentD X z) t = trappedOnTurn Y (componentD Y z) t := by
  rcases h with ⟨hno, hc⟩ | ⟨h1, h2⟩
  · constructor
    · rw [noLibD_congr Y (componentD Y z) (componentD X z) (fun q => (hc q).symm)]
      exact noLib_g hag hoX (fun r hr => comp_in hno hr)
    · rw [trappedOnTurn_congr Y (componentD Y z) (componentD X z) t (fun q => (hc q).symm)]
      exact trapped_lg hag hoX (fun r hr => comp_in hno hr) t
  · refine ⟨by rw [h1, h2], ?_⟩
    unfold trappedOnTurn
    rw [h1, h2]
    rfl

/-- Reading a q-stone of K as a stone of color c.opp keeps `OutC c`. -/
theorem rk_outC {c : DKind} (hc : c ≠ .r) (ho : OutC c X K) {z : Nat} (hz : K z) (hzr : kindAt X z = some .r) :
    OutC c (replaceKind X z c.opp) K := by
  intro u v hu hvb hadj hv
  have hvz : v ≠ z := fun h => hv (h ▸ hz)
  rcases ho u v hu hvb hadj hv with ⟨hk, hlib⟩
  rw [rk_kind_ne X c.opp hvz]
  refine ⟨hk, fun hvk => ?_⟩
  rcases (noLibD_eq_false_iff X _).mp (hlib hvk) with ⟨q, hqb, hqe, r, hr, hqr⟩
  have hsub : ∀ m, m ∈ componentD X v → m ∈ componentD (replaceKind X z c.opp) v :=
    componentD_transport_rel X _ c.opp v hvk (fun m hm => by
      have hmk := componentD_kind X v c.opp hvk m hm
      have hmz : m ≠ z := by
        intro h; rw [h, hzr] at hmk
        cases c with
        | b => exact absurd hmk (by decide)
        | w => exact absurd hmk (by decide)
        | r => exact hc rfl
      rw [rk_kind_ne X c.opp hmz]; exact hmk)
  exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, by rw [rk_occ]; exact hqe, r, hsub r hr, hqr⟩

end

/-! ### Part A, continued: the capture test of a chain of K -/

theorem opp_of_ne {k c : DKind} (hk : k ≠ .r) (hc : c ≠ .r) (h : k ≠ c) : k = c.opp := by
  cases k <;> cases c <;> first | rfl | exact absurd rfl hk | exact absurd rfl hc | exact absurd rfl h

theorem stb_val {D : Display n} {z : Nat} {k : DKind} (hk : kindAt D z = some k) (hkr : k ≠ .r)
    (c : DKind) (t : Nat) :
    stoneTrappedBy D z c t = (if k == c.opp then trappedOnTurn D (componentD D z) t else false) := by
  unfold stoneTrappedBy
  rw [hk]
  cases k with
  | r => exact absurd rfl hkr
  | b => rfl
  | w => rfl

theorem stb_val_r {D : Display n} {z : Nat} (hk : kindAt D z = some .r) (c : DKind) (t : Nat) :
    stoneTrappedBy D z c t =
      trappedOnTurn (replaceKind D z c.opp) (componentD (replaceKind D z c.opp) z) t := by
  unfold stoneTrappedBy
  rw [hk]

theorem st_val {D : Display n} {z : Nat} {k : DKind} (hk : kindAt D z = some k) (hkr : k ≠ .r)
    (c : DKind) :
    stoneTrapped D z c = (if k == c.opp then noLibD D (componentD D z) else false) := by
  unfold stoneTrapped
  rw [hk]
  cases k with
  | r => exact absurd rfl hkr
  | b => rfl
  | w => rfl

theorem st_val_r {D : Display n} {z : Nat} (hk : kindAt D z = some .r) (c : DKind) :
    stoneTrapped D z c = noLibD (replaceKind D z c.opp) (componentD (replaceKind D z c.opp) z) := by
  unfold stoneTrapped
  rw [hk]

section
variable {X Y : Display n} {K : Nat → Prop}

/-- What a capture test reads of the chain of z, from the dichotomy: liberties, trapped on turn t,
    stamps of this turn, and how it compares with a list l. -/
theorem chainvals2 (hag : GetAgree X Y K) (hoX : OutOcc X K) {z : Nat}
    (h : (¬ Exits X K z ∧ ∀ q, q ∈ componentD X z ↔ q ∈ componentD Y z) ∨
      (noLibD X (componentD X z) = false ∧ noLibD Y (componentD Y z) = false)) (t : Nat)
    (l : List Nat) :
    (!(trappedOnTurn X (componentD X z) t &&
      !((componentD X z).any fun q => stampAt X q == t && kindAt X q != some .r))) =
    (!(trappedOnTurn Y (componentD Y z) t &&
      !((componentD Y z).any fun q => stampAt Y q == t && kindAt Y q != some .r))) ∧
    (!((componentD X z).all l.contains && l.all (componentD X z).contains) &&
      noLibD X (componentD X z)) =
    (!((componentD Y z).all l.contains && l.all (componentD Y z).contains) &&
      noLibD Y (componentD Y z)) := by
  have hv := chainvals hag hoX h t
  rcases h with ⟨hno, hc⟩ | ⟨h1, h2⟩
  · refine ⟨?_, ?_⟩
    · rw [hv.2, any_congr_mem (componentD X z) (componentD Y z) _ hc]
      rw [any_pw (fun q hq => by
        have hqK : K q := comp_in hno ((hc q).mpr hq)
        rw [hag.stamp (Or.inl hqK), hag.kind (Or.inl hqK)])]
    · rw [all_congr_mem (componentD X z) (componentD Y z) l.contains hc,
        all_pw (fun x _ => contains_congr_mem (componentD X z) (componentD Y z) x hc), hv.1]
  · have ht1 : trappedOnTurn X (componentD X z) t = false := by unfold trappedOnTurn; rw [h1]; rfl
    have ht2 : trappedOnTurn Y (componentD Y z) t = false := by unfold trappedOnTurn; rw [h2]; rfl
    rw [ht1, ht2, h1, h2]
    simp

/-- The dichotomy for a stone z of K or next to it, of kind other than c, read by a chain of color
    c: z of kind c.opp (`zdich`), or a q-stone of K. -/
theorem zdich2 {c : DKind} (hag : GetAgree X Y K) (hoX : OutC c X K) (hoY : OutC c Y K) {z : Nat}
    (hzb : z ∈ allIdx n) (hz : K z ∨ Bd n K z) {k : DKind} (hk : kindAt X z = some k)
    (hkk : k = c.opp ∨ k = .r) :
    (¬ Exits X K z ∧ ∀ q, q ∈ componentD X z ↔ q ∈ componentD Y z) ∨
    (noLibD X (componentD X z) = false ∧ noLibD Y (componentD Y z) = false) := by
  rcases hkk with rfl | rfl
  · rcases zdich hag hoX hoY hzb hz hk with ⟨_, h1, h2⟩ | h
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h
  · have hzK : K z := by
      rcases hz with h | ⟨hzK, _, u, hu, hadj⟩
      · exact h
      · rcases (hoX u z hu hzb hadj hzK).1 with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
    exact dich_g hag hoX.exit_r hoY.exit_r hzb hzK hk

/-- **The capture test of a chain of K of color c is the same on X and on Y**, when the points next to
    K are stones and those of the other color have a chain with a liberty, on both. -/
theorem isCaptured_g {c : DKind} (hc : c ≠ .r) (hag : GetAgree X Y K) (hoX : OutC c X K)
    (hoY : OutC c Y K) {l : List Nat} (hl : ∀ r, r ∈ l → K r)
    (hfull : ∀ r v, r ∈ l → v ∈ allIdx n → adjI n v r = true → kindAt X v = some c → v ∈ l)
    (t : Nat) : isCaptured X l c t = isCaptured Y l c t := by
  have hOX : OutOcc X K := hoX.occ
  have hcc : c ≠ c.opp := by cases c <;> first | decide | exact absurd rfl hc
  unfold isCaptured isCapturedOT residualCap
  have hT := trapped_lg hag hOX hl t
  have hN := noLib_g hag hOX hl
  have hA := adj_filter hag hl
  have hR : ((allIdx n).filter fun z => kindAt X z == some .r && l.any fun q => adjI n z q) =
      ((allIdx n).filter fun z => kindAt Y z == some .r && l.any fun q => adjI n z q) := by
    apply List.filter_congr
    intro z hzb
    cases ha : l.any (fun q => adjI n z q) with
    | false => simp
    | true => rw [hag.kind (near hl hzb ha)]
  -- the stones next to l: in K or next to it, of a kind other than c
  have hadjS : ∀ z, z ∈ ((allIdx n).filter fun z => occD Y z && !l.contains z &&
      l.any fun q => adjI n z q) → z ∈ allIdx n ∧ (K z ∨ Bd n K z) ∧
      ∃ k, kindAt X z = some k ∧ (k = c.opp ∨ k = .r) := by
    intro z hz
    have hz' := List.mem_filter.mp hz
    have hzo : occD Y z = true ∧ l.contains z = false ∧ l.any (fun q => adjI n z q) = true := by
      have := hz'.2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hzn := near hl hz'.1 hzo.2.2
    refine ⟨hz'.1, hzn, ?_⟩
    have hox : occD X z = true := by rw [hag.occ hzn]; exact hzo.1
    cases hkx : kindAt X z with
    | none => rw [occ_false_of_kind hkx] at hox; exact absurd hox (by simp)
    | some k =>
      refine ⟨k, rfl, ?_⟩
      by_cases hkr : k = .r
      · exact Or.inr hkr
      · left
        apply opp_of_ne hkr hc
        intro hkc
        rcases List.any_eq_true.mp hzo.2.2 with ⟨r, hr, hadj⟩
        have := hfull r z hr hz'.1 hadj (by rw [hkx, hkc])
        rw [List.contains_iff_mem.mpr this] at hzo
        exact absurd hzo.2.1 (by simp)
  -- Condition 2
  have h2 : (((allIdx n).filter fun z => kindAt Y z == some .r && l.any fun q => adjI n z q).all
      fun r => (allIdx n).all fun z =>
        !(adjI n z r && (kindAt X z == some .b || kindAt X z == some .w) &&
          (!((componentD X z).all l.contains && l.all (componentD X z).contains) &&
            noLibD X (componentD X z) && kindAt X z != some c))) =
      (((allIdx n).filter fun z => kindAt Y z == some .r && l.any fun q => adjI n z q).all
      fun r => (allIdx n).all fun z =>
        !(adjI n z r && (kindAt Y z == some .b || kindAt Y z == some .w) &&
          (!((componentD Y z).all l.contains && l.all (componentD Y z).contains) &&
            noLibD Y (componentD Y z) && kindAt Y z != some c))) := by
    apply all_pw
    intro r hr
    have hr' := List.mem_filter.mp hr
    have hrr : kindAt Y r = some .r ∧ l.any (fun q => adjI n r q) = true := by
      have := hr'.2
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this
    have hrZ : K r := by
      rcases near hl hr'.1 hrr.2 with h | h
      · exact h
      · rcases h with ⟨hrK, hrb, u, hu, hadj⟩
        have hrk : kindAt X r = some .r := by
          rw [hag.kind (Or.inr ⟨hrK, hrb, u, hu, hadj⟩)]; exact hrr.1
        rcases (hoX u r hu hrb hadj hrK).1 with h | h <;> rw [h] at hrk <;> exact absurd hrk (by decide)
    apply all_pw
    intro z hzb
    cases hadj : adjI n z r with
    | false => simp
    | true =>
      have hz := near1 hrZ hzb hadj
      have hky := hag.kind hz
      cases hkx : kindAt X z with
      | none => rw [hkx] at hky; rw [← hky]; simp
      | some k =>
        rw [hkx] at hky
        rw [← hky]
        by_cases hkr : k = .r
        · subst hkr
          have e1 : (DKind.r == DKind.b) = false := rfl
          have e2 : (DKind.r == DKind.w) = false := rfl
          simp [e1, e2]
        · by_cases hkc : k = c
          · subst hkc; simp
          · have hko := opp_of_ne hkr hc hkc
            have hd := (chainvals2 hag hOX (zdich2 hag hoX hoY hzb hz hkx (Or.inl hko)) t l).2
            simp only [Bool.true_and]
            rw [Bool.and_assoc, Bool.and_assoc, ← Bool.and_assoc (!_), hd, Bool.and_assoc]
  -- Conditions 3a, 4, 5
  have h3 : (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !((kindAt X z == some c.opp || kindAt X z == some .r) && stoneTrappedBy X z c t)) =
      (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !((kindAt Y z == some c.opp || kindAt Y z == some .r) && stoneTrappedBy Y z c t)) := by
    apply all_pw
    intro z hz
    obtain ⟨hzb, hzn, k, hkx, hkk⟩ := hadjS z hz
    have hky : kindAt Y z = some k := by rw [← hag.kind hzn]; exact hkx
    rcases hkk with rfl | rfl
    · rw [stb_val hkx (by cases c <;> first | decide | exact absurd rfl hc) c t,
        stb_val hky (by cases c <;> first | decide | exact absurd rfl hc) c t, hkx, hky]
      simp only [beq_self_eq_true, if_true]
      rw [(chainvals hag hOX (zdich2 hag hoX hoY hzb hzn hkx (Or.inl rfl)) t).2]
    · have hzK : K z := by
        rcases hzn with h | ⟨hzK, _, u, hu, hadj⟩
        · exact h
        · rcases (hoX u z hu hzb hadj hzK).1 with h | h <;> rw [h] at hkx <;> exact absurd hkx (by decide)
      rw [stb_val_r hkx c t, stb_val_r hky c t, hkx, hky]
      have hag2 := rk_agree hag hzK c.opp
      have ho2X := rk_outC hc hoX hzK hkx
      have ho2Y := rk_outC hc hoY hzK hky
      have hk2 : kindAt (replaceKind X z c.opp) z = some c.opp := rk_kind_self hkx
      rw [(chainvals hag2 ho2X.occ (zdich2 hag2 ho2X ho2Y hzb (Or.inl hzK) hk2 (Or.inl rfl)) t).2]
  have h4 : (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !((kindAt X z == some c.opp || kindAt X z == some .r) && stoneTrapped X z c)) =
      (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !((kindAt Y z == some c.opp || kindAt Y z == some .r) && stoneTrapped Y z c)) := by
    apply all_pw
    intro z hz
    obtain ⟨hzb, hzn, k, hkx, hkk⟩ := hadjS z hz
    have hky : kindAt Y z = some k := by rw [← hag.kind hzn]; exact hkx
    rcases hkk with rfl | rfl
    · rw [st_val hkx (by cases c <;> first | decide | exact absurd rfl hc) c,
        st_val hky (by cases c <;> first | decide | exact absurd rfl hc) c, hkx, hky]
      simp only [beq_self_eq_true, if_true]
      rw [(chainvals hag hOX (zdich2 hag hoX hoY hzb hzn hkx (Or.inl rfl)) t).1]
    · have hzK : K z := by
        rcases hzn with h | ⟨hzK, _, u, hu, hadj⟩
        · exact h
        · rcases (hoX u z hu hzb hadj hzK).1 with h | h <;> rw [h] at hkx <;> exact absurd hkx (by decide)
      rw [st_val_r hkx c, st_val_r hky c, hkx, hky]
      have hag2 := rk_agree hag hzK c.opp
      have ho2X := rk_outC hc hoX hzK hkx
      have ho2Y := rk_outC hc hoY hzK hky
      have hk2 : kindAt (replaceKind X z c.opp) z = some c.opp := rk_kind_self hkx
      rw [(chainvals hag2 ho2X.occ (zdich2 hag2 ho2X ho2Y hzb (Or.inl hzK) hk2 (Or.inl rfl)) t).1]
  have h5 : (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !(trappedOnTurn X (componentD X z) t &&
        !((componentD X z).any fun q => stampAt X q == t && kindAt X q != some .r))) =
      (((allIdx n).filter fun z => occD Y z && !l.contains z && l.any fun q => adjI n z q).all
      fun z => !(trappedOnTurn Y (componentD Y z) t &&
        !((componentD Y z).any fun q => stampAt Y q == t && kindAt Y q != some .r))) := by
    apply all_pw
    intro z hz
    obtain ⟨hzb, hzn, k, hkx, hkk⟩ := hadjS z hz
    exact (chainvals2 hag hOX (zdich2 hag hoX hoY hzb hzn hkx hkk) t l).1
  have hS : l.all (fun q => stampAt X q != t) = l.all (fun q => stampAt Y q != t) :=
    all_pw (fun q hq => by rw [hag.stamp (Or.inl (hl q hq))])
  simp only []
  rw [hT, hN, hA, hR, h2, h3, h4, h5, hS]

end

/-! ### Part B: the cluster -/

/-- A cluster of D for White's alive set A, held by the black chain of l0. -/
structure Cluster (D : Display n) (A : Nat → Bool) (K : Nat → Prop) (l0 : Nat) : Prop where
  board : ∀ x, K x → x ∈ allIdx n
  full : ∀ x, K x → occD D x = true
  lb : kindAt D l0 = some .b
  l0b : l0 ∈ allIdx n
  llib : noLibD D (componentD D l0) = false
  out : ∀ u v, K u → v ∈ allIdx n → adjI n v u = true → ¬ K v →
    Sw A D v = true ∨ (v ∈ componentD D l0 ∧ (kindAt D u = some .r ∨ kindAt D u = some .w))
  qL : ∀ x, K x → kindAt D x = some .r → ∃ p, p ∈ componentD D l0 ∧ adjI n p x = true
  qS : ∀ x, K x → kindAt D x = some .r →
    ∃ y s, y ∈ componentD D x ∧ s ∈ allIdx n ∧ Sw A D s = true ∧ adjI n s y = true
  wq : ∀ x, K x → kindAt D x = some .w →
    ∃ y r, y ∈ componentD D x ∧ K r ∧ kindAt D r = some .r ∧ adjI n r y = true
  stand : ∀ x k, K x → kindAt D x = some k → k ≠ .r → ∀ t, isCaptured D (componentD D x) k t = false

/-- The white stones of A are white, and their chains have a liberty. -/
def WallLib (D X : Display n) (A : Nat → Bool) : Prop :=
  ∀ v, Sw A D v = true → kindAt X v = some .w ∧ noLibD X (componentD X v) = false

/-- Before L is captured: K and the points next to it as on D, L whole. -/
structure P1 (D X : Display n) (A : Nat → Bool) (K : Nat → Prop) (l0 : Nat) : Prop where
  ag : GetAgree X D K
  lint : ∀ p, p ∈ componentD D l0 → kindAt X p = some .b
  wall : WallLib D X A

/-- After: the white stones and q-stones of K are white, each in a chain with a white stone of A. -/
structure P2 (D X : Display n) (A : Nat → Bool) (K : Nat → Prop) : Prop where
  kw : ∀ x, K x → (kindAt D x = some .w ∨ kindAt D x = some .r) →
    kindAt X x = some .w ∧ ∃ s, Sw A D s = true ∧ s ∈ componentD X x
  wall : WallLib D X A

section
variable {D X : Display n} {A : Nat → Bool} {K : Nat → Prop} {l0 : Nat}

theorem sw_w {v : Nat} (h : Sw A D v = true) : kindAt D v = some .w := by
  simp only [Sw, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem comp_board {Y : Display n} {x q : Nat} (hxb : x ∈ allIdx n) {k : DKind} (hk : kindAt Y x = some k)
    (hq : q ∈ componentD Y x) : q ∈ allIdx n :=
  ConnK_board hxb ((componentD_mem_iff Y x k hk q).mp hq)

/-- A stone next to a chain, of its kind, is in it. -/
theorem comp_close {Y : Display n} {x r v : Nat} {k : DKind} (hk : kindAt Y x = some k)
    (hr : r ∈ componentD Y x) (hvb : v ∈ allIdx n) (hvk : kindAt Y v = some k)
    (hadj : adjI n v r = true) : v ∈ componentD Y x :=
  (componentD_mem_iff Y x k hk v).mpr (ConnK.step ((componentD_mem_iff Y x k hk r).mp hr) hvb hvk hadj)

/-- L is one chain on X while its stones stand. -/
theorem l_sub (hC : Cluster D A K l0) (hl : ∀ p, p ∈ componentD D l0 → kindAt X p = some .b) :
    ∀ p, p ∈ componentD D l0 → p ∈ componentD X l0 :=
  componentD_transport_rel D X .b l0 hC.lb hl

theorem l_comp (hC : Cluster D A K l0) (hl : ∀ p, p ∈ componentD D l0 → kindAt X p = some .b)
    {p : Nat} (hp : p ∈ componentD D l0) : ∀ q, q ∈ componentD X p ↔ q ∈ componentD X l0 :=
  componentD_eq_mem X l0 p .b hC.l0b (hl l0 (componentD_mem_self D l0 .b hC.lb)) (l_sub hC hl p hp)

/-- A point next to K, outside it: a white stone of A, or a stone of L. -/
theorem bd_cases (hC : Cluster D A K l0) {v : Nat} (hv : Bd n K v) :
    Sw A D v = true ∨ v ∈ componentD D l0 := by
  rcases hv with ⟨hvK, hvb, u, hu, hadj⟩
  rcases hC.out u v hu hvb hadj hvK with h | h
  · exact Or.inl h
  · exact Or.inr h.1

theorem P1.outb (hC : Cluster D A K l0) (h : P1 D X A K l0) : OutC .b X K := by
  intro u v hu hvb hadj hv
  rcases hC.out u v hu hvb hadj hv with hS | ⟨hL, _⟩
  · exact ⟨Or.inr (h.wall v hS).1, fun _ => (h.wall v hS).2⟩
  · refine ⟨Or.inl (h.lint v hL), fun hw => ?_⟩
    rw [h.lint v hL] at hw; exact absurd hw (by decide)

/-- While L has a liberty on X, a white chain of K reads it as on D. -/
theorem P1.outw (hC : Cluster D A K l0) (h : P1 D X A K l0)
    (hlib : noLibD X (componentD X l0) = false) : OutC .w X K := by
  intro u v hu hvb hadj hv
  rcases hC.out u v hu hvb hadj hv with hS | ⟨hL, _⟩
  · refine ⟨Or.inr (h.wall v hS).1, fun hb => ?_⟩
    rw [(h.wall v hS).1] at hb; exact absurd hb (by decide)
  · refine ⟨Or.inl (h.lint v hL), fun _ => ?_⟩
    rw [noLibD_congr X _ _ (l_comp hC h.lint hL)]
    exact hlib

/-- A black stone of K never meets L: the chains of black stones of K never leave K. -/
theorem P1.exitb (hC : Cluster D A K l0) (h : P1 D X A K l0) : ExitLib X K .b := by
  intro u v hu hvb hadj hv huk hvk
  rcases hC.out u v hu hvb hadj hv with hS | ⟨_, hur⟩
  · rw [(h.wall v hS).1] at hvk; exact absurd hvk (by decide)
  · rw [← h.ag.kind (Or.inl hu), huk] at hur; rcases hur with hur | hur <;> exact absurd hur (by decide)

theorem P1.exitw (h : P1 D X A K l0) (hC : Cluster D A K l0) : ExitLib X K .w := by
  intro u v hu hvb hadj hv _ hvk
  rcases hC.out u v hu hvb hadj hv with hS | ⟨hL, _⟩
  · exact (h.wall v hS).2
  · rw [h.lint v hL] at hvk; exact absurd hvk (by decide)

/-- D itself is in the first state. -/
theorem p1_self (hC : Cluster D A K l0) (hw : WallLib D D A) : P1 D D A K l0 :=
  ⟨fun _ _ => rfl, fun p hp => componentD_kind D l0 .b hC.lb p hp, hw⟩

/-- **No chain of K is captured before L is.** -/
theorem p1_not_cap (hC : Cluster D A K l0) (hwD : WallLib D D A) (h : P1 D X A K l0) {x : Nat} (hx : K x)
    (t : Nat) {k' : DKind} (hk' : k' ≠ .r) : x ∉ capturedOf X t k' := by
  intro hm
  rcases (mem_capturedOf X t k' x).mp hm with ⟨p, hpb, hkp, hcap, hxp⟩
  have hxk : kindAt X x = some k' := componentD_kind X p k' hkp x hxp
  have hxb := hC.board x hx
  have hcx : isCaptured X (componentD X x) k' t = true := by
    rw [isCaptured_congr X (componentD X x) (componentD X p) k' t
      (componentD_eq_mem X p x k' hpb hkp hxp)]
    exact hcap
  have hkD : kindAt D x = some k' := by rw [← h.ag.kind (Or.inl hx)]; exact hxk
  have hD := p1_self hC hwD
  have hfull : ∀ r v, r ∈ componentD X x → v ∈ allIdx n → adjI n v r = true →
      kindAt X v = some k' → v ∈ componentD X x := fun r v hr hvb hvk hadj => comp_close hxk hr hvb hadj hvk
  -- the agreement with D, when it applies
  have agree : ∀ (hoX : OutC k' X K) (hoD : OutC k' D K) (heX : ExitLib X K k') (heD : ExitLib D K k'), False := by
    intro hoX hoD heX heD
    rcases dich_g h.ag heX heD hxb hx hxk with ⟨hno, hc⟩ | ⟨h1, _⟩
    · rw [isCaptured_g hk' h.ag hoX hoD (fun r hr => comp_in hno hr) hfull t,
        isCaptured_congr D (componentD X x) (componentD D x) k' t hc, hC.stand x k' hx hkD hk' t] at hcx
      exact absurd hcx (by simp)
    · have := noLibD_of_isCaptured hcx
      rw [h1] at this; exact absurd this (by simp)
  cases k' with
  | r => exact hk' rfl
  | b => exact agree (h.outb hC) (hD.outb hC) (h.exitb hC) (hD.exitb hC)
  | w =>
    by_cases hlib : noLibD X (componentD X l0) = false
    · exact agree (h.outw hC hlib) (hD.outw hC hC.llib) (h.exitw hC) (hD.exitw hC)
    · -- L has no liberty: Condition 2 holds the white chain of x
      have hLn : noLibD X (componentD X l0) = true := by
        cases hh : noLibD X (componentD X l0) with
        | false => exact absurd hh hlib
        | true => rfl
      rcases dich_g h.ag (h.exitw hC) (hD.exitw hC) hxb hx hxk with ⟨_, hc⟩ | ⟨h1, _⟩
      · rcases hC.wq x hx hkD with ⟨y, r, hy, hr, hrk, hry⟩
        have hyX : y ∈ componentD X x := (hc y).mpr hy
        rcases hC.qL r hr hrk with ⟨pp, hpp, hppr⟩
        have hrb := hC.board r hr
        have hrX : kindAt X r = some .r := by rw [h.ag.kind (Or.inl hr)]; exact hrk
        have h2 := cond2_of_isCaptured hcx
        have hrin : r ∈ (allIdx n).filter fun z =>
            kindAt X z == some DKind.r && (componentD X x).any fun q => adjI n z q := by
          refine List.mem_filter.mpr ⟨hrb, ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨hrX, List.any_eq_true.mpr ⟨y, hyX, hry⟩⟩
        have h3 := List.all_eq_true.mp h2 r hrin
        have hppb := comp_board hC.l0b hC.lb hpp
        have h4 := List.all_eq_true.mp h3 pp hppb
        have hppk : kindAt X pp = some .b := h.lint pp hpp
        have hnl : noLibD X (componentD X pp) = true := by
          rw [noLibD_congr X _ _ (l_comp hC h.lint hpp)]; exact hLn
        have hnot : ((componentD X pp).all (componentD X x).contains &&
            (componentD X x).all (componentD X pp).contains) = false := by
          cases hh : (componentD X pp).all (componentD X x).contains with
          | false => rfl
          | true =>
            have := List.all_eq_true.mp hh pp (componentD_mem_self X pp .b hppk)
            have hm := List.contains_iff_mem.mp this
            rw [componentD_kind X x .w hxk pp hm] at hppk
            exact absurd hppk (by decide)
        dsimp only at h4
        rw [hppk, hnl, hnot, hppr] at h4
        simp at h4
      · have := noLibD_of_isCaptured hcx
        rw [h1] at this; exact absurd this (by simp)

end

/-! ### Part B, continued: a round of the capture reduction -/

section
variable {D X : Display n} {A : Nat → Bool} {K : Nat → Prop} {l0 : Nat}

/-- A captured set holds whole chains. -/
theorem cap_chain {Y : Display n} {t : Nat} {k : DKind} {x y : Nat} (hx : x ∈ capturedOf Y t k)
    (hy : y ∈ componentD Y x) : y ∈ capturedOf Y t k := by
  rcases (mem_capturedOf Y t k x).mp hx with ⟨p, hpb, hkp, hcap, hxp⟩
  have h1 := componentD_eq_mem Y p x k hpb hkp hxp
  exact (mem_capturedOf Y t k y).mpr ⟨p, hpb, hkp, hcap, (h1 y).mp hy⟩

/-- A white stone of A is never in a captured set. -/
theorem wall_nc (h : WallLib D X A) {v : Nat} (hv : Sw A D v = true) (t : Nat) (k : DKind) :
    v ∉ capturedOf X t k :=
  not_captured_of_lib (h v hv).1 (h v hv).2 t k

/-- A point of L is captured exactly when l0 is. -/
theorem l_cap (hC : Cluster D A K l0) (h : P1 D X A K l0) {p : Nat} (hp : p ∈ componentD D l0) (t : Nat) :
    p ∈ capturedOf X t .b ↔ l0 ∈ capturedOf X t .b := by
  have hc := l_comp hC h.lint hp
  constructor
  · intro hm; exact cap_chain hm ((hc l0).mpr (componentD_mem_self X l0 .b (h.lint l0
      (componentD_mem_self D l0 .b hC.lb))))
  · intro hm; exact cap_chain hm (l_sub hC h.lint p hp)

/-- No stone next to a stone of K is captured white; one is captured black only when L is, and a q-stone of K has
    one when L is. -/
theorem q_nbrs (hC : Cluster D A K l0) (hwD : WallLib D D A) (h : P1 D X A K l0) {x : Nat} (hx : K x)
    (t : Nat) :
    (capturedOf X t .w).any (fun q => adjI n x q) = false ∧
    ((capturedOf X t .b).any (fun q => adjI n x q) = true → l0 ∈ capturedOf X t .b) ∧
    (l0 ∈ capturedOf X t .b → kindAt D x = some .r → (capturedOf X t .b).any (fun q => adjI n x q) = true) := by
  have hy : ∀ y k', k' ≠ .r → y ∈ capturedOf X t k' → adjI n x y = true →
      y ∈ componentD D l0 ∧ k' = .b := by
    intro y k' hk' hy hadj
    have hyb := cap_board hy
    by_cases hyK : K y
    · exact absurd hy (p1_not_cap hC hwD h hyK t hk')
    · rcases bd_cases hC ⟨hyK, hyb, x, hx, adjI_symm hadj⟩ with hS | hL
      · exact absurd hy (wall_nc h.wall hS t k')
      · refine ⟨hL, ?_⟩
        have := cap_kind hy
        rw [h.lint y hL] at this
        exact (Option.some.inj this).symm
  constructor
  · cases hh : (capturedOf X t .w).any (fun q => adjI n x q) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp hh with ⟨y, hyc, hadj⟩
      have := (hy y .w (by decide) hyc hadj).2
      exact absurd this (by decide)
  · constructor
    · intro hh
      rcases List.any_eq_true.mp hh with ⟨y, hyc, hadj⟩
      exact (l_cap hC h (hy y .b (by decide) hyc hadj).1 t).mp hyc
    · intro hcap hr
      rcases hC.qL x hx hr with ⟨p, hp, hpx⟩
      exact List.any_eq_true.mpr ⟨p, (l_cap hC h hp t).mpr hcap, adjI_symm hpx⟩

/-- A stone of K that is no q-stone keeps its cell; a q-stone of K turns white exactly when L is
    captured. -/
theorem p1_get (hC : Cluster D A K l0) (hwD : WallLib D D A) (h : P1 D X A K l0) {x : Nat} (hx : K x)
    (t : Nat) :
    (basicCap X t).get x =
      if l0 ∈ capturedOf X t .b ∧ kindAt D x = some .r then (X.get x).map (fun c => (DKind.w, c.2))
      else X.get x := by
  have hxl : x < n*n := mem_allIdx.mp (hC.board x hx)
  rw [basicCap_get' X t x hxl]
  have hnc : (capturedOf X t .b ++ capturedOf X t .w).contains x = false := by
    cases hc : (capturedOf X t .b ++ capturedOf X t .w).contains x with
    | false => rfl
    | true =>
      rcases List.mem_append.mp (List.contains_iff_mem.mp hc) with hm | hm
      · exact absurd hm (p1_not_cap hC hwD h hx t (by decide))
      · exact absurd hm (p1_not_cap hC hwD h hx t (by decide))
  have hq := q_nbrs hC hwD h hx t
  rw [hnc, hq.1]
  simp only [Bool.and_false, Bool.false_eq_true, if_false]
  have hkx : kindAt X x = kindAt D x := h.ag.kind (Or.inl hx)
  by_cases hcr : l0 ∈ capturedOf X t .b ∧ kindAt D x = some .r
  · rw [if_pos hcr, hq.2.2 hcr.1 hcr.2, hkx, hcr.2]
    rfl
  · rw [if_neg hcr]
    cases hh : (capturedOf X t .b).any (fun q => adjI n x q) with
    | false => simp
    | true =>
      -- a stone of K next to a captured stone of L that is no q-stone keeps its cell
      have hxr : kindAt D x ≠ some .r := fun hr => hcr ⟨hq.2.1 hh, hr⟩
      rw [hkx]
      cases hk : kindAt D x with
      | none => simp
      | some k =>
        cases k with
        | r => exact absurd hk hxr
        | b => simp
        | w => simp

/-- A point next to K keeps its cell, unless L is captured and it is a stone of L. -/
theorem p1_bd (hC : Cluster D A K l0) (h : P1 D X A K l0) {v : Nat} (hv : Bd n K v) (t : Nat)
    (hn : ¬ l0 ∈ capturedOf X t .b) : (basicCap X t).get v = X.get v := by
  have hvl : v < n*n := mem_allIdx.mp hv.2.1
  rcases bd_cases hC hv with hS | hL
  · exact basicCap_keep X t v hvl (wall_nc h.wall hS t .b) (wall_nc h.wall hS t .w)
      (by rw [(h.wall v hS).1]; decide)
  · refine basicCap_keep X t v hvl (fun hm => hn ((l_cap hC h hL t).mp hm)) (fun hm => ?_)
      (by rw [h.lint v hL]; decide)
    have := cap_kind hm
    rw [h.lint v hL] at this; exact absurd this (by decide)

/-- The wall after a round. -/
theorem wall_round (h : WallLib D X A) (hSb : ∀ v, Sw A D v = true → v ∈ allIdx n) (t : Nat) :
    WallLib D (basicCap X t) A := by
  intro v hv
  have hvb := hSb v hv
  have hk := (h v hv).1
  refine ⟨?_, lib_stays X t v hvb hk (by decide) (h v hv).2⟩
  rw [kind_of_get (basicCap_keep X t v (mem_allIdx.mp hvb) (not_captured_of_lib hk (h v hv).2 t .b)
    (not_captured_of_lib hk (h v hv).2 t .w) (by rw [hk]; decide))]
  exact hk

end

/-! ### Part B, continued: the rounds, the stages, a turn -/

section
variable {D X : Display n} {A : Nat → Bool} {K : Nat → Prop} {l0 : Nat}

/-- The q-group of a q-stone of K lies in K. -/
theorem qpath (hC : Cluster D A K l0) {x q : Nat} (hx : K x) (h : ConnK D .r x q) :
    K q ∧ (q = x ∨ kindAt D q = some .r) := by
  induction h with
  | refl => exact ⟨hx, Or.inl rfl⟩
  | @step j q _ hqb hqk hadj ih =>
    refine ⟨?_, Or.inr hqk⟩
    apply Classical.byContradiction
    intro hq
    rcases bd_cases hC ⟨hq, hqb, j, ih.1, hadj⟩ with hS | hL
    · rw [sw_w hS] at hqk; exact absurd hqk (by decide)
    · rw [componentD_kind D l0 .b hC.lb q hL] at hqk; exact absurd hqk (by decide)

/-- A path of kind k0 on D through points of kind k1 on Y is a path of kind k1 on Y. -/
theorem path_kind {Y : Display n} {k0 k1 : DKind} {x q : Nat} (h : ConnK D k0 x q)
    (hw : ∀ z, ConnK D k0 x z → kindAt Y z = some k1) : ConnK Y k1 x q := by
  induction h with
  | refl => exact ConnK.refl
  | @step j q hj hqb hqk hadj ih =>
    exact ConnK.step ih hqb (hw q (ConnK.step hj hqb hqk hadj)) hadj

theorem p1_round_n (hC : Cluster D A K l0) (hwD : WallLib D D A) (hSb : ∀ v, Sw A D v = true → v ∈ allIdx n)
    (h : P1 D X A K l0) (t : Nat) (hn : ¬ l0 ∈ capturedOf X t .b) : P1 D (basicCap X t) A K l0 := by
  refine ⟨?_, ?_, wall_round h.wall hSb t⟩
  · intro q hq
    rcases hq with hq | hq
    · rw [p1_get hC hwD h hq t, if_neg (fun hc => hn hc.1)]
      exact h.ag q (Or.inl hq)
    · rw [p1_bd hC h hq t hn]; exact h.ag q (Or.inr hq)
  · intro p hp
    have hpb := comp_board hC.l0b hC.lb hp
    rw [kind_of_get (basicCap_keep X t p (mem_allIdx.mp hpb) (fun hm => hn ((l_cap hC h hp t).mp hm))
      (fun hm => by have := cap_kind hm; rw [h.lint p hp] at this; exact absurd this (by decide))
      (by rw [h.lint p hp]; decide))]
    exact h.lint p hp

theorem p1_round_c (hC : Cluster D A K l0) (hwD : WallLib D D A) (hSb : ∀ v, Sw A D v = true → v ∈ allIdx n)
    (h : P1 D X A K l0) (t : Nat) (hc : l0 ∈ capturedOf X t .b) : P2 D (basicCap X t) A K := by
  have hconv : ∀ y, K y → kindAt D y = some .r → kindAt (basicCap X t) y = some .w := by
    intro y hy hyr
    unfold kindAt
    rw [p1_get hC hwD h hy t, if_pos ⟨hc, hyr⟩]
    have hyX : kindAt X y = some .r := by rw [h.ag.kind (Or.inl hy)]; exact hyr
    unfold kindAt at hyX
    cases hg : X.get y with
    | none => rw [hg] at hyX; exact absurd hyX (by simp)
    | some cc => rfl
  have hkeep : ∀ y, K y → kindAt D y ≠ some .r → (basicCap X t).get y = X.get y := by
    intro y hy hyr
    rw [p1_get hC hwD h hy t, if_neg (fun hcc => hyr hcc.2)]
  -- a q-stone of K: white, in a chain with a white stone of A
  have hq : ∀ x, K x → kindAt D x = some .r → ∃ s, Sw A D s = true ∧ s ∈ componentD (basicCap X t) x := by
    intro x hx hxr
    rcases hC.qS x hx hxr with ⟨y, s, hy, hsb, hS, hsy⟩
    have hxw := hconv x hx hxr
    have hpath : ConnK (basicCap X t) .w x y := by
      refine path_kind ((componentD_mem_iff D x .r hxr y).mp hy) (fun z hz => ?_)
      rcases qpath hC hx hz with ⟨hzK, hzx | hzr⟩
      · rw [hzx]; exact hxw
      · exact hconv z hzK hzr
    have hyc : y ∈ componentD (basicCap X t) x := (componentD_mem_iff _ x .w hxw y).mpr hpath
    have hsw : kindAt (basicCap X t) s = some .w := (wall_round h.wall hSb t s hS).1
    exact ⟨s, hS, comp_close hxw hyc hsb hsw hsy⟩
  refine ⟨fun x hx hxk => ?_, wall_round h.wall hSb t⟩
  rcases hxk with hxw | hxr
  · have hxb := hC.board x hx
    have hxX : kindAt X x = some .w := by rw [h.ag.kind (Or.inl hx)]; exact hxw
    have hxw' : kindAt (basicCap X t) x = some .w := by
      rw [kind_of_get (hkeep x hx (by rw [hxw]; decide))]; exact hxX
    refine ⟨hxw', ?_⟩
    by_cases hex : Exits X K x
    · rcases exit_g hx hxX hex with ⟨u, v, hu, hv, hvb, hadj, _, hvk, hvc⟩
      rcases hC.out u v hu hvb hadj hv with hS | ⟨hL, _⟩
      · have hlib : noLibD X (componentD X x) = false := by
          rw [noLibD_congr X _ _ (fun q => (componentD_eq_mem X x v .w hxb hxX hvc q).symm)]
          exact (h.wall v hS).2
        refine ⟨v, hS, componentD_transport_rel X _ .w x hxX (fun m hm => ?_) v hvc⟩
        rw [kind_of_get (chain_stays X t x hxb hxX (by decide) hlib m hm)]
        exact componentD_kind X x .w hxX m hm
      · rw [h.lint v hL] at hvk; exact absurd hvk (by decide)
    · have hcmp := comp_g h.ag hx hxX hex
      rcases hC.wq x hx hxw with ⟨y, r, hy, hr, hrr, hry⟩
      have hyX : y ∈ componentD X x := (hcmp y).mpr hy
      have hsub : ∀ m, m ∈ componentD X x → m ∈ componentD (basicCap X t) x :=
        componentD_transport_rel X _ .w x hxX (fun m hm => by
          have hmK : K m := comp_in hex hm
          have hmk := componentD_kind X x .w hxX m hm
          rw [kind_of_get (hkeep m hmK (by rw [← h.ag.kind (Or.inl hmK), hmk]; decide))]
          exact hmk)
      have hrw := hconv r hr hrr
      have hrc : r ∈ componentD (basicCap X t) x :=
        comp_close hxw' (hsub y hyX) (hC.board r hr) hrw hry
      rcases hq r hr hrr with ⟨s, hS, hs⟩
      have he := componentD_eq_mem (basicCap X t) x r .w hxb hxw' hrc
      exact ⟨s, hS, (he s).mp hs⟩
  · exact ⟨hconv x hx hxr, hq x hx hxr⟩

theorem p2_round (hC : Cluster D A K l0) (hSb : ∀ v, Sw A D v = true → v ∈ allIdx n)
    (h : P2 D X A K) (t : Nat) : P2 D (basicCap X t) A K := by
  refine ⟨fun x hx hxk => ?_, wall_round h.wall hSb t⟩
  rcases h.kw x hx hxk with ⟨hxw, s, hS, hs⟩
  have hxb := hC.board x hx
  have hlib : noLibD X (componentD X x) = false := by
    rw [noLibD_congr X _ _ (fun q => (componentD_eq_mem X x s .w hxb hxw hs q).symm)]
    exact (h.wall s hS).2
  have hkm : ∀ m, m ∈ componentD X x → kindAt (basicCap X t) m = some .w := fun m hm => by
    rw [kind_of_get (chain_stays X t x hxb hxw (by decide) hlib m hm)]
    exact componentD_kind X x .w hxw m hm
  exact ⟨hkm x (componentD_mem_self X x .w hxw), s, hS,
    componentD_transport_rel X _ .w x hxw hkm s hs⟩

/-- The two states, through the capture fixpoint and the stages. -/
theorem capFix_cl (hC : Cluster D A K l0) (hwD : WallLib D D A) (hSb : ∀ v, Sw A D v = true → v ∈ allIdx n)
    (fuel : Nat) : ∀ (X : Display n) (t : Nat), (P1 D X A K l0 ∨ P2 D X A K) →
    (P1 D (capFix fuel X t) A K l0 ∨ P2 D (capFix fuel X t) A K) := by
  induction fuel with
  | zero => intro X t h; exact h
  | succ f ih =>
    intro X t h
    simp only [capFix]
    split
    · exact h
    · apply ih
      rcases h with h | h
      · by_cases hc : l0 ∈ capturedOf X t .b
        · exact Or.inr (p1_round_c hC hwD hSb h t hc)
        · exact Or.inl (p1_round_n hC hwD hSb h t hc)
      · exact Or.inr (p2_round hC hSb h t)

theorem stages_cl (hC : Cluster D A K l0) (hwD : WallLib D D A) (hSb : ∀ v, Sw A D v = true → v ∈ allIdx n)
    (fuel : Nat) : ∀ (X : Display n) (t : Nat), (P1 D X A K l0 ∨ P2 D X A K) →
    (P1 D (stages fuel X t) A K l0 ∨ P2 D (stages fuel X t) A K) := by
  induction fuel with
  | zero => intro X t h; exact h
  | succ f ih =>
    intro X t h
    simp only [stages]
    split
    · exact h
    · have h1 := capFix_cl hC hwD hSb (n*n+1) X t h
      split
      · exact h
      · exact ih _ (t - 1) h1

end

/-! ### Part B, continued: Black's stone, the decoherence, a turn, the run -/

section
variable {D X : Display n} {A : Nat → Bool} {K : Nat → Prop} {l0 : Nat}

/-- Each white stone of A has a chain with two liberties. -/
def Wall2 (D X : Display n) (A : Nat → Bool) : Prop :=
  ∀ v, Sw A D v = true → kindAt X v = some .w ∧
    ∃ q1 q2, q1 ≠ q2 ∧ q1 ∈ allIdx n ∧ q2 ∈ allIdx n ∧ occD X q1 = false ∧ occD X q2 = false ∧
      (∃ r, r ∈ componentD X v ∧ adjI n q1 r = true) ∧ (∃ r, r ∈ componentD X v ∧ adjI n q2 r = true)

theorem wall2_wall (h : Wall2 D X A) : WallLib D X A := fun v hv => by
  rcases h v hv with ⟨hk, q1, _, _, hb1, _, ho1, _, ⟨r, hr, hqr⟩, _⟩
  exact ⟨hk, (noLibD_eq_false_iff _ _).mpr ⟨q1, hb1, ho1, r, hr, hqr⟩⟩

theorem wall_placed (h : Wall2 D X A) {t j : Nat} (hje : kindAt X j = none) :
    WallLib D (placedT X t .b j) A := by
  intro v hv
  rcases h v hv with ⟨hk, q1, q2, h12, hb1, hb2, ho1, ho2, ⟨r1, hr1, ha1⟩, ⟨r2, hr2, ha2⟩⟩
  have hvj : v ≠ j := by intro e; rw [e, hje] at hk; exact absurd hk (by simp)
  have hsub : ∀ m, m ∈ componentD X v → m ∈ componentD (placedT X t .b j) v :=
    componentD_transport_rel X _ .w v hk (fun m hm => by
      have hmk := componentD_kind X v .w hk m hm
      have hmj : m ≠ j := by intro e; rw [e, hje] at hmk; exact absurd hmk (by simp)
      rw [pT_kind_ne X t .b j m hmj]; exact hmk)
  refine ⟨by rw [pT_kind_ne X t .b j v hvj]; exact hk, ?_⟩
  by_cases hq : q1 = j
  · have hq2 : q2 ≠ j := fun e => h12 (hq.trans e.symm)
    exact (noLibD_eq_false_iff _ _).mpr ⟨q2, hb2, by rw [pT_occ_ne X t .b j q2 hq2]; exact ho2,
      r2, hsub r2 hr2, ha2⟩
  · exact (noLibD_eq_false_iff _ _).mpr ⟨q1, hb1, by rw [pT_occ_ne X t .b j q1 hq]; exact ho1,
      r1, hsub r1 hr1, ha1⟩

theorem p1_placed (hC : Cluster D A K l0) (h : P1 D X A K l0) (h2 : Wall2 D X A) {t j : Nat}
    (hje : kindAt X j = none) : P1 D (placedT X t .b j) A K l0 := by
  have hjo : occD X j = false := occ_false_of_kind hje
  have hne : ∀ q, K q ∨ Bd n K q → q ≠ j := by
    intro q hq e
    rw [e] at hq
    rcases hq with hq | hq
    · have := hC.full j hq
      rw [← h.ag.occ (Or.inl hq), hjo] at this; exact absurd this (by simp)
    · rcases bd_cases hC hq with hS | hL
      · rw [(h.wall j hS).1] at hje; exact absurd hje (by simp)
      · rw [h.lint j hL] at hje; exact absurd hje (by simp)
  refine ⟨fun q hq => (pT_get_ne X t .b j q (hne q hq)).trans (h.ag q hq), fun p hp => ?_,
    wall_placed h2 hje⟩
  have hpj : p ≠ j := by intro e; rw [e] at hp; rw [h.lint j hp] at hje; exact absurd hje (by simp)
  rw [pT_kind_ne X t .b j p hpj]; exact h.lint p hp

theorem p2_placed (h : P2 D X A K) (h2 : Wall2 D X A) {t j : Nat}
    (hje : kindAt X j = none) : P2 D (placedT X t .b j) A K := by
  refine ⟨fun x hx hxk => ?_, wall_placed h2 hje⟩
  rcases h.kw x hx hxk with ⟨hxw, s, hS, hs⟩
  have hkm : ∀ m, m ∈ componentD X x → kindAt (placedT X t .b j) m = some .w := fun m hm => by
    have hmk := componentD_kind X x .w hxw m hm
    have hmj : m ≠ j := by intro e; rw [e, hje] at hmk; exact absurd hmk (by simp)
    rw [pT_kind_ne X t .b j m hmj]; exact hmk
  exact ⟨hkm x (componentD_mem_self X x .w hxw), s, hS, componentD_transport_rel X _ .w x hxw hkm s hs⟩

/-- No q-group of K decoheres: it touches L and a white stone of A. -/
theorem p1_nodeco (hC : Cluster D A K l0) (h : P1 D X A K l0) {x : Nat} (hx : K x)
    (hxr : kindAt X x = some .r) (c : DKind) : ¬ Deco X x c := by
  intro ⟨_, _, _, hall⟩
  have hxD : kindAt D x = some .r := by rw [← h.ag.kind (Or.inl hx)]; exact hxr
  rcases hC.qS x hx hxD with ⟨y, s, hy, hsb, hS, hsy⟩
  have hyX : y ∈ componentD X x := by
    refine (componentD_mem_iff X x .r hxr y).mpr (path_kind ((componentD_mem_iff D x .r hxD y).mp hy)
      (fun z hz => ?_))
    rcases qpath hC hx hz with ⟨hzK, hzx | hzr⟩
    · rw [hzx]; exact hxr
    · rw [h.ag.kind (Or.inl hzK)]; exact hzr
  have h1 := hall y s hyX hsb hsy (by rw [(h.wall s hS).1]; decide)
  rw [(h.wall s hS).1] at h1
  rcases hC.qL x hx hxD with ⟨p, hp, hpx⟩
  have h2 := hall x p (componentD_mem_self X x .r hxr) (comp_board hC.l0b hC.lb hp) hpx
    (by rw [h.lint p hp]; decide)
  rw [h.lint p hp] at h2
  have e1 := Option.some.inj h1.1
  have e2 := Option.some.inj h2.1
  rw [← e1] at e2
  exact absurd e2 (by decide)

theorem wall_deco (hwf : WFD X) (h : WallLib D X A) : WallLib D (decohere X) A := by
  intro v hv
  rcases h v hv with ⟨hk, hlib⟩
  refine ⟨by rw [kind_deco_ne_r hwf (by rw [hk]; decide)]; exact hk, ?_⟩
  rcases (noLibD_eq_false_iff X _).mp hlib with ⟨q, hqb, hqe, r, hr, hqr⟩
  have hsub : ∀ m, m ∈ componentD X v → m ∈ componentD (decohere X) v :=
    componentD_transport_rel X _ .w v hk (fun m hm => by
      have hmk := componentD_kind X v .w hk m hm
      rw [kind_deco_ne_r hwf (by rw [hmk]; decide)]; exact hmk)
  exact (noLibD_eq_false_iff _ _).mpr ⟨q, hqb, by rw [occ_deco hwf]; exact hqe, r, hsub r hr, hqr⟩

theorem p1_deco (hC : Cluster D A K l0) (hwf : WFD X) (h : P1 D X A K l0) : P1 D (decohere X) A K l0 := by
  have hget : ∀ q, K q ∨ Bd n K q → (decohere X).get q = X.get q := by
    intro q hq
    rw [get_deco hwf q]
    have hnd : ∀ c, ¬ Deco X q c := by
      intro c hd
      rcases hq with hq | hq
      · exact p1_nodeco hC h hq hd.1 c hd
      · have := hd.1
        rcases bd_cases hC hq with hS | hL
        · rw [(h.wall q hS).1] at this; exact absurd this (by decide)
        · rw [h.lint q hL] at this; exact absurd this (by decide)
    rw [if_neg (hnd .b), if_neg (hnd .w)]
  refine ⟨fun q hq => (hget q hq).trans (h.ag q hq), fun p hp => ?_, wall_deco hwf h.wall⟩
  rw [kind_deco_ne_r hwf (by rw [h.lint p hp]; decide)]; exact h.lint p hp

theorem p2_deco (hwf : WFD X) (h : P2 D X A K) : P2 D (decohere X) A K := by
  refine ⟨fun x hx hxk => ?_, wall_deco hwf h.wall⟩
  rcases h.kw x hx hxk with ⟨hxw, s, hS, hs⟩
  have hkm : ∀ m, m ∈ componentD X x → kindAt (decohere X) m = some .w := fun m hm => by
    have hmk := componentD_kind X x .w hxw m hm
    rw [kind_deco_ne_r hwf (by rw [hmk]; decide)]; exact hmk
  exact ⟨hkm x (componentD_mem_self X x .w hxw), s, hS, componentD_transport_rel X _ .w x hxw hkm s hs⟩

/-- **One turn** of Black alone. -/
theorem turn_cl (hC : Cluster D A K l0) (hwD : WallLib D D A) (hSb : ∀ v, Sw A D v = true → v ∈ allIdx n)
    (hwf : WFD X) (h : P1 D X A K l0 ∨ P2 D X A K) (h2 : Wall2 D X A) (t : Nat) (m : Option Nat)
    (hm : ∀ j, m = some j → kindAt X j = none) :
    P1 D (decohere (resolveTurn X t m none)) A K l0 ∨ P2 D (decohere (resolveTurn X t m none)) A K := by
  have hP : P1 D (placeJoint X t m none) A K l0 ∨ P2 D (placeJoint X t m none) A K := by
    cases m with
    | none => exact h
    | some j =>
      rw [placeJoint_left]
      rcases h with h | h
      · exact Or.inl (p1_placed hC h h2 (hm j rfl))
      · exact Or.inr (p2_placed h h2 (hm j rfl))
  have hS := stages_cl hC hwD hSb (t+1) _ t hP
  have hwR : WFD (resolveTurn X t m none) := resolveTurn_wfd X t m none hwf
  rcases hS with h | h
  · exact Or.inl (p1_deco hC hwR h)
  · exact Or.inr (p2_deco hwR h)

end

section
variable {D : Display n} {A : Nat → Bool} {HA : Nat → Nat} {K : Nat → Prop} {l0 : Nat}

theorem binv_wall2 {X : Display n} {t : Nat} (h : BInv A HA (Sw A D) (Reg n (Sw A D) (n*n)) X t) :
    Wall2 D X A := by
  intro v hv
  have hSA : A v = true := by
    simp only [Sw, Bool.and_eq_true] at hv
    exact hv.1
  have hAZ : ∀ x, Reg n (Sw A D) (n*n) x → A x = false := fun x hx =>
    absurd (reg_start hx).board (fun h' => Nat.lt_irrefl _ (mem_allIdx.mp h'))
  have hvw := h.sw v hv
  exact ⟨hvw, (wall_libs h.alive hAZ hSA hvw).1⟩

/-- **A cluster stands.** D: the position of the count; A an alive set of White; K a cluster of D held
    by the black chain of l0. Whatever Black plays alone (the app's turns), a white stone of K stays
    white, and a q-stone of K stays a q-stone or turns white. -/
theorem cluster_run (hwD : WFD D) (hA : Alive (swapD D) A HA) {t : Nat} (ht : 0 < t)
    (hst : StampsBelow D t) (hC : Cluster D A K l0) (ms : List (Option Nat)) (hL : AppBLegal D t ms) :
    ∀ x, K x → (kindAt D x = some .w ∨ kindAt D x = some .r) →
      kindAt (appBlackRun D t ms) x = kindAt D x ∨ kindAt (appBlackRun D t ms) x = some .w := by
  have hSA : ∀ v, Sw A D v = true → A v = true := by
    intro v hv
    simp only [Sw, Bool.and_eq_true] at hv
    exact hv.1
  have hSw : ∀ v, Sw A D v = true → kindAt D v = some .w := fun v hv => sw_w hv
  have hAZ : ∀ x, Reg n (Sw A D) (n*n) x → A x = false := fun x hx =>
    absurd (reg_start hx).board (fun h' => Nat.lt_irrefl _ (mem_allIdx.mp h'))
  have hSb : ∀ v, Sw A D v = true → v ∈ allIdx n := fun v hv => hA.pre.board v (hSA v hv)
  have h0 : BInv A HA (Sw A D) (Reg n (Sw A D) (n*n)) D t :=
    ⟨hwD, ht, hst, hA, hSw, fun _ hx =>
      absurd (reg_start hx).board (fun h' => Nat.lt_irrefl _ (mem_allIdx.mp h'))⟩
  have hwallD : WallLib D D A := wall2_wall (binv_wall2 h0)
  have key : ∀ (ms : List (Option Nat)) (X : Display n) (t' : Nat),
      BInv A HA (Sw A D) (Reg n (Sw A D) (n*n)) X t' → (P1 D X A K l0 ∨ P2 D X A K) →
      AppBLegal X t' ms → (P1 D (appBlackRun X t' ms) A K l0 ∨ P2 D (appBlackRun X t' ms) A K) := by
    intro ms
    induction ms with
    | nil => intro X t' _ h _; exact h
    | cons m ms ih =>
      intro X t' h hP hL'
      have hm : ∀ j, m = some j → j ∈ allIdx n ∧ kindAt (swapD X) j = none := fun j hj =>
        ⟨(hL'.1 j hj).1, by rw [kindAt_swapD, (hL'.1 j hj).2]; rfl⟩
      have h1 := BInv.deco (h.step hAZ hSA m hm)
      have hT := turn_cl hC hwallD hSb h.wf hP (binv_wall2 h) t' m (fun j hj => (hL'.1 j hj).2)
      exact ih _ (t'+1) h1 hT hL'.2
  intro x hx hxk
  rcases key ms D t h0 (Or.inl (p1_self hC hwallD)) hL with h | h
  · left; exact h.ag.kind (Or.inl hx)
  · right; exact (h.kw x hx hxk).1

end

/-! ### Part C: the score with frozen zones and clusters -/

section
variable {D : Display n} {A : Nat → Bool} {HA : Nat → Nat} {t : Nat} {ms : List (Option Nat)}

variable (hwD : WFD D) (hA : Alive (swapD D) A HA) (ht : 0 < t) (hst : StampsBelow D t)
  (hL : AppBLegal D t ms) {O Q KK : Nat → Prop}
  (hO1 : ∀ p q, O p → Reg n (Sw A D) p q → O q)
  (hQ1 : ∀ p q, Q p → Reg n (Sw A D) p q → Q q)
  (hQf : ∀ p, Q p → Frozen D (Reg n (Sw A D) p)) (hQz : ∀ p, Q p → Reg n (Sw A D) p p)
  (hO2 : ∀ p, Reg n (Sw A D) p p → (Open D (Sw A D) p ∨ ¬ CleanZ D (Reg n (Sw A D) p)) → O p ∨ Q p)
  (hKO : ∀ p, KK p → O p) (hKQ : ∀ p, KK p → ¬ Q p)
  (hKc : ∀ p, KK p → ∃ (K : Nat → Prop) (l0 : Nat), K p ∧ Cluster D A K l0)

include hwD hA ht hst hL hKc in
/-- A white stone or q-stone of a cluster is, at the end, white or as it was. -/
theorem kk_end {x : Nat} (hx : KK x) (hk : kindAt D x = some .w ∨ kindAt D x = some .r) :
    kindAt (endApp D t ms) x = kindAt D x ∨ kindAt (endApp D t ms) x = some .w := by
  rcases hKc x hx with ⟨K, l0, hxK, hC⟩
  have hB := binv_off hwD hA ht hst hL
  have h := cluster_run hwD hA ht hst hC ms hL x hxK hk
  have hnb : ¬ (kindAt (appBlackRun D t ms) x = some .b) := by
    rcases h with h | h <;> rw [h] <;> rcases hk with hk | hk <;> first | rw [hk]; decide | decide
  unfold endApp
  rw [kind_end _ hB.wf, if_neg (fun hc => hnb hc.1)]
  exact h

include hwD hA ht hst hL hKc in
theorem kk_b {x : Nat} (hx : KK x) (hxe : kindAt (endApp D t ms) x = some .b ∨ kindAt (endApp D t ms) x = none) :
    kindAt D x = some .b := by
  rcases hKc x hx with ⟨K, l0, hxK, hC⟩
  have hoc := hC.full x hxK
  cases hk : kindAt D x with
  | none => rw [occ_false_of_kind hk] at hoc; exact absurd hoc (by simp)
  | some k =>
    cases k with
    | b => rfl
    | w =>
      rcases kk_end hwD hA ht hst hL hKc hx (Or.inl hk) with h | h <;> rw [h] at hxe <;>
        first | (rw [hk] at hxe; rcases hxe with h' | h' <;> exact absurd h' (by simp)) |
          (rcases hxe with h' | h' <;> exact absurd h' (by simp))
    | r =>
      rcases kk_end hwD hA ht hst hL hKc hx (Or.inr hk) with h | h <;> rw [h] at hxe <;>
        first | (rw [hk] at hxe; rcases hxe with h' | h' <;> exact absurd h' (by simp)) |
          (rcases hxe with h' | h' <;> exact absurd h' (by simp))

include hwD hA ht hst hL hO1 hQ1 hQf hO2 hKc in
theorem counts_b_clu {x : Nat} (h : Counts (endApp D t ms) .b x) :
    (O x ∧ ¬ KK x) ∨ (KK x ∧ kindAt D x = some .b) ∨ (Q x ∧ kindAt D x = some .b) := by
  rcases counts_b_frz hwD hA ht hst hL hO1 hQ1 hQf hO2 h with hO | hQ
  · by_cases hK : KK x
    · right; left
      refine ⟨hK, kk_b hwD hA ht hst hL hKc hK ?_⟩
      rcases h with h | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    · exact Or.inl ⟨hO, hK⟩
  · exact Or.inr (Or.inr hQ)

include hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 hKc in
theorem counts_w_clu (hS : ∃ s, Sw A D s = true) {x : Nat} (hxb : x ∈ allIdx n)
    (hx : (¬ O x ∧ ¬ Q x) ∨ (Q x ∧ kindAt D x = some .w) ∨ (KK x ∧ kindAt D x = some .w)) :
    Counts (endApp D t ms) .w x := by
  rcases hx with h | h | ⟨hK, hw⟩
  · exact counts_w_frz hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 hS hxb (Or.inl h)
  · exact counts_w_frz hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 hS hxb (Or.inr h)
  · left
    rcases kk_end hwD hA ht hst hL hKc hK (Or.inl hw) with h | h
    · rw [h]; exact hw
    · exact h

include hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 hKO hKQ hKc in
/-- **The score with frozen zones and clusters.** Black runs alone from D, then his stones that White
    alone could capture come off. Black's area is at most the points of O outside the clusters and the
    black stones of D in the clusters and the frozen zones; White's at least the points outside O and
    the frozen zones and the white stones of D in the frozen zones and the clusters. -/
theorem score_clu (hS : ∃ s, Sw A D s = true) :
    area (endApp D t ms) .b ≤ card n (fun x => O x ∧ ¬ KK x) + card n (fun x => KK x ∧ kindAt D x = some .b) +
      card n (fun x => Q x ∧ kindAt D x = some .b) ∧
    n*n + card n (fun x => Q x ∧ kindAt D x = some .w) + card n (fun x => KK x ∧ kindAt D x = some .w) ≤
      area (endApp D t ms) .w + card n O + card n Q := by
  constructor
  · rw [area_cb, card_cb, card_cb, card_cb]
    have h1 := len_or (l := allIdx n) (h := cb fun x => Counts (endApp D t ms) .b x)
      (f := cb fun x => O x ∧ ¬ KK x)
      (g := cb fun x => (KK x ∧ kindAt D x = some .b) ∨ (Q x ∧ kindAt D x = some .b))
      (fun x _ hx => by
        rw [cb_true, cb_true]
        exact counts_b_clu hwD hA ht hst hL hO1 hQ1 hQf hO2 hKc ((cb_true _ _).mp hx))
    have h2 := len_or (l := allIdx n)
      (h := cb fun x => (KK x ∧ kindAt D x = some .b) ∨ (Q x ∧ kindAt D x = some .b))
      (f := cb fun x => KK x ∧ kindAt D x = some .b) (g := cb fun x => Q x ∧ kindAt D x = some .b)
      (fun x _ hx => by rw [cb_true] at hx; rw [cb_true, cb_true]; exact hx)
    omega
  · rw [area_cb, card_cb, card_cb, card_cb, card_cb]
    have hw := filter_len_le (l := allIdx n)
      (f := cb fun x => (¬ O x ∧ ¬ Q x) ∨ (Q x ∧ kindAt D x = some .w) ∨ (KK x ∧ kindAt D x = some .w))
      (g := cb fun x => Counts (endApp D t ms) .w x)
      (fun x hx h => (cb_true _ _).mpr
        (counts_w_clu hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 hKc hS hx ((cb_true _ _).mp h)))
    have h1 := len_split (l := allIdx n)
      (h := cb fun x => (¬ O x ∧ ¬ Q x) ∨ (Q x ∧ kindAt D x = some .w) ∨ (KK x ∧ kindAt D x = some .w))
      (f := cb fun x => ¬ O x ∧ ¬ Q x)
      (g := cb fun x => (Q x ∧ kindAt D x = some .w) ∨ (KK x ∧ kindAt D x = some .w))
      (fun x _ => by rw [cb_true, cb_true, cb_true])
      (fun x _ h => by
        rw [cb_true, cb_true] at h
        rcases h.2 with h' | h'
        · exact h.1.2 h'.1
        · exact h.1.1 (hKO x h'.1))
    have h2 := len_split (l := allIdx n)
      (h := cb fun x => (Q x ∧ kindAt D x = some .w) ∨ (KK x ∧ kindAt D x = some .w))
      (f := cb fun x => Q x ∧ kindAt D x = some .w) (g := cb fun x => KK x ∧ kindAt D x = some .w)
      (fun x _ => by rw [cb_true, cb_true, cb_true])
      (fun x _ h => by rw [cb_true, cb_true] at h; exact hKQ x h.2.1 h.1.1)
    have h3 := len_compl (l := allIdx n) (f := cb fun x => O x ∨ Q x) (g := cb fun x => ¬ O x ∧ ¬ Q x)
      (fun x _ => by
        rw [cb_true]
        constructor
        · intro h
          cases hc : cb (fun x => O x ∨ Q x) x with
          | false => rfl
          | true =>
            rw [cb_true] at hc
            rcases hc with h' | h'
            · exact absurd h' h.1
            · exact absurd h' h.2
        · intro h
          refine ⟨fun hO => ?_, fun hQ => ?_⟩
          · have : cb (fun x => O x ∨ Q x) x = true := (cb_true _ _).mpr (Or.inl hO)
            rw [h] at this; exact absurd this (by simp)
          · have : cb (fun x => O x ∨ Q x) x = true := (cb_true _ _).mpr (Or.inr hQ)
            rw [h] at this; exact absurd this (by simp))
    have h4 := len_or (l := allIdx n) (h := cb fun x => O x ∨ Q x) (f := cb O) (g := cb Q)
      (fun x _ h => by rw [cb_true] at h; rw [cb_true, cb_true]; exact h)
    have hlen : (allIdx n).length = n*n := by simp [allIdx]
    omega

include hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 hKO hKQ hKc in
/-- **Checkmate with frozen zones and clusters never takes a win the defender could secure.** -/
theorem mate_safe_clu (hS : ∃ s, Sw A D s = true) {aC dC : Nat}
    (hd : card n (fun x => O x ∧ ¬ KK x) + card n (fun x => KK x ∧ kindAt D x = some .b) +
      card n (fun x => Q x ∧ kindAt D x = some .b) ≤ dC)
    (ha : aC + card n O + card n Q ≤
      n*n + card n (fun x => Q x ∧ kindAt D x = some .w) + card n (fun x => KK x ∧ kindAt D x = some .w))
    (hm : dC < aC) :
    area (endApp D t ms) .b < area (endApp D t ms) .w := by
  have h := score_clu hwD hA ht hst hL hO1 hQ1 hQf hQz hO2 hKO hKQ hKc hS
  omega

end

end SgoCluster
