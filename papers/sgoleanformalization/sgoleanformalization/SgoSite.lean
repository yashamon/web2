/- SgoSite.lean — the site's turn, as a function the kernel runs.

   The site plays the paper's rules (rule D: `SgoDisplay.resolveTurn`) with two additions.
   (1) The suicide clause, at a conflict: when the point is a classical suicide for exactly
   one player, the other player's stone is placed (`conflictKindSite`); otherwise the
   paper's placement rule decides (`conflictKind`).
   (2) The decoherence, at the end of the turn (SgoDeco, the app's rule 5.5).
   SgoDeco defines the decoherence through a proposition (`Deco`), so its `decohere` does not
   run. Here `decoB` decides `Deco` (`decoB_iff`), and `decohereC`, built on it, equals
   `decohere` (`decohereC_eq`).

   `resolveTurnSite`: the site's turn. `site_solo_b`, `site_solo_w`: a turn in which one
   player passes is the turn of SgoDeco's runs. So `siteBlackRun` is `appBlackRun` and
   `siteWhiteRun` is `appWhiteRun` (`siteBlackRun_eq`, `siteWhiteRun_eq`): the checkmate
   theorems (`noRobZ_app`, `SgoScore.score_app`) speak of this function.

   The engine's sheets of the site's rules (TestSite.lean, made by the app's engine) are
   checked against `resolveTurnSite` by `native_decide`.
-/
import SgoDeco

open SgoDisplay SgoDeco

namespace SgoSite

variable {n : Nat}

/-- A stone of color c at the empty i is a classical suicide: it leaves no component of the
    other color next to it without liberties, and its own component has no liberty. -/
def classicalSuicide (D : Display n) (t i : Nat) (c : DKind) : Bool :=
  !wouldTrap D t i c && (let D2 := D.set i (some (c, t)); noLibD D2 (componentD D2 i))

/-- The site's stone at a conflict at i: the suicide clause, then the paper's rule. -/
def conflictKindSite (D : Display n) (t i : Nat) : DKind :=
  let sb := classicalSuicide D t i .b
  let sw := classicalSuicide D t i .w
  if sb && !sw then .w else if sw && !sb then .b else conflictKind D t i

/-- Joint placement with the site's conflict rule. -/
def placeJointSite (D : Display n) (t : Nat) (m0 m1 : Option Nat) : Display n :=
  match m0, m1 with
  | some p0, some p1 =>
    if p0 == p1 then D.set p0 (some (conflictKindSite D t p0, t))
    else (D.set p0 (some (.b, t))).set p1 (some (.w, t))
  | some p0, none => D.set p0 (some (.b, t))
  | none, some p1 => D.set p1 (some (.w, t))
  | none, none => D

/-- `Deco` decided. -/
def decoB (D : Display n) (x : Nat) (c : DKind) : Bool :=
  kindAt D x == some .r && noLibD D (componentD D x) &&
  (componentD D x).any (fun y => (allIdx n).any fun z => adjI n z y && kindAt D z == some c) &&
  (componentD D x).all (fun y => (allIdx n).all fun z =>
    !adjI n z y || kindAt D z == some .r || (kindAt D z == some c && !noLibD D (componentD D z)))

theorem decoB_iff (D : Display n) (x : Nat) (c : DKind) : decoB D x c = true ↔ Deco D x c := by
  unfold decoB Deco
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨y, hy, z, hz, h3⟩⟩, h4⟩
    refine ⟨h1, h2, ⟨y, z, hy, hz, h3.1, h3.2⟩, ?_⟩
    intro y' z' hy' hz' hadj hr
    have h := h4 y' hy' z' hz'
    simp only [hadj, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rcases h with h | h
    · exact absurd h hr
    · exact h
  · rintro ⟨h1, h2, ⟨y, z, hy, hz, ha, hk⟩, h4⟩
    refine ⟨⟨⟨h1, h2⟩, ⟨y, hy, z, hz, ?_⟩⟩, ?_⟩
    · exact ⟨ha, hk⟩
    · intro y' hy' z' hz'
      cases hadj : adjI n z' y' with
      | false => simp
      | true =>
        by_cases hr : kindAt D z' = some .r
        · simp [hr]
        · have h := h4 y' z' hy' hz' hadj hr
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
            Bool.not_eq_true']
          exact Or.inr h

/-- The decoherence, runnable. -/
def decohereC (D : Display n) : Display n :=
  ⟨(Array.range (n*n)).map fun x =>
    if decoB D x .b then (D.get x).map (fun cs => (DKind.b, cs.2))
    else if decoB D x .w then (D.get x).map (fun cs => (DKind.w, cs.2)) else D.get x⟩

open Classical in
/-- **It is SgoDeco's decoherence.** -/
theorem decohereC_eq (D : Display n) : decohereC D = decohere D := by
  unfold decohereC decohere
  congr 1
  congr 1
  funext x
  by_cases hb : Deco D x .b
  · rw [if_pos ((decoB_iff D x .b).mpr hb), if_pos hb]
  · rw [if_neg (fun h => hb ((decoB_iff D x .b).mp h)), if_neg hb]
    by_cases hw : Deco D x .w
    · rw [if_pos ((decoB_iff D x .w).mpr hw), if_pos hw]
    · rw [if_neg (fun h => hw ((decoB_iff D x .w).mp h)), if_neg hw]

/-- **The site's turn**: the site's placement, the paper's stages, the decoherence. -/
def resolveTurnSite (D : Display n) (t : Nat) (m0 m1 : Option Nat) : Display n :=
  decohereC (stages (t + 1) (placeJointSite D t m0 m1) t)

/-- Black alone: SgoDeco's turn. -/
theorem site_solo_b (D : Display n) (t : Nat) (m : Option Nat) :
    resolveTurnSite D t m none = decohere (resolveTurn D t m none) := by
  unfold resolveTurnSite resolveTurn
  rw [decohereC_eq]
  cases m <;> rfl

/-- White alone: SgoDeco's turn. -/
theorem site_solo_w (D : Display n) (t : Nat) (m : Option Nat) :
    resolveTurnSite D t none m = decohere (resolveTurn D t none m) := by
  unfold resolveTurnSite resolveTurn
  rw [decohereC_eq]
  cases m <;> rfl

/-- Black's run alone (White passing), on the site's turns. -/
def siteBlackRun : Display n → Nat → List (Option Nat) → Display n
  | D, _, [] => D
  | D, t, m :: ms => siteBlackRun (resolveTurnSite D t m none) (t+1) ms

/-- White's run alone (Black passing), on the site's turns. -/
def siteWhiteRun : Display n → Nat → List (Option Nat) → Display n
  | D, _, [] => D
  | D, t, m :: ms => siteWhiteRun (resolveTurnSite D t none m) (t+1) ms

theorem siteBlackRun_eq : ∀ (ms : List (Option Nat)) (D : Display n) (t : Nat),
    siteBlackRun D t ms = appBlackRun D t ms
  | [], _, _ => rfl
  | m :: ms, D, t => by
    show siteBlackRun (resolveTurnSite D t m none) (t+1) ms = appBlackRun (decohere (resolveTurn D t m none)) (t+1) ms
    rw [site_solo_b]
    exact siteBlackRun_eq ms _ _

theorem siteWhiteRun_eq : ∀ (ms : List (Option Nat)) (D : Display n) (t : Nat),
    siteWhiteRun D t ms = appWhiteRun D t ms
  | [], _, _ => rfl
  | m :: ms, D, t => by
    show siteWhiteRun (resolveTurnSite D t none m) (t+1) ms = appWhiteRun (decohere (resolveTurn D t none m)) (t+1) ms
    rw [site_solo_w]
    exact siteWhiteRun_eq ms _ _

end SgoSite
