/- Audit.lean — the verification certificate.

   Run:
     lake env lean Audit.lean

   Expected output, exactly these sixty-four lines (the first fifteen are the paper's
   theorems; the other forty-nine, from releases 1.7 and 1.8, the checkmate rule of the
   game as played on the site, with its suicide clause and decoherence; seven of these need
   only part of the standard trio):
     'lem_onestage_final' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoThm.thm52' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoThm.spectrum_full' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoKWit.not_faithful_kp1' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoGames.lem_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoGames.lem_dynamics_2' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoGames.lem_dynamics_3' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoGames.thm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoThm.lem_familysymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoGames.lem_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoGames.lem_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoGames.thm_zero_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoThm.go_radius_spectrum_full' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoGoMin.go_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoGoMin.go_radius_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoLife.alive_white_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoLife.alive_white_run' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoLife.alive_black_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoLife.aliveB_sound' depends on axioms: [propext, Quot.sound]
     'SgoLife.twoHalves_taken' depends on axioms: [propext]
     'SgoLife.twoRooms_alive' depends on axioms: [propext, Quot.sound]
     'SgoLife.bentThree_taken' depends on axioms: [propext]
     'SgoLife.twoRings_taken' depends on axioms: [propext]
     'SgoLife.plusAndEye_taken' depends on axioms: [propext]
     'SgoLife.build' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoLife.build_white' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSolo.exists_min' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSolo.Min.two_thin' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSolo.converse' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSolo.converse_sgo' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSolo.safe_iff_alive' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSolo.safe_iff_alive_white' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoMate.nest' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoMate.noRob' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoMate.noRob_run' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoMate.noRob_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoMate.adjI_par' depends on axioms: [propext, Quot.sound]
     'SgoMate.nestQ' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoMate.noRobQ' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoMate.noRobQ_run' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoZone.ZoneMove.resolve_w' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoZoneRun.zrun_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSoloZ.zconverse' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSafeZ.zsafe_alive' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoMateZ.BInv.run' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoMateZ.noRobZ' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoDeco.alive_deco' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoDeco.alive_white_run_app' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoDeco.zsafe_alive_app' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoDeco.noRobZ_app' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoScore.board_conn' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoScore.score_app' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoScore.mate_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSite.decohereC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSite.siteBlackRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoSite.siteWhiteRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoAliveG.aliveG_max' depends on axioms: [propext, Classical.choice, Quot.sound]
     'SgoAliveG.aliveG_alive' depends on axioms: [propext, Classical.choice, Quot.sound]

   The three axioms are the standard axioms of classical reasoning in Lean's
   core library. What must NOT appear:
     - sorryAx            — would mean an incomplete proof;
     - Lean.ofReduceBool  — would mean a native_decide dependence
                            (trusting the compiler, a larger base).
   Neither occurs in the theorem's cone. The separate 3×3
   exhaustive artifact (Exhaust.lean) does use native_decide, and its
   audit line shows Lean.ofReduceBool — that artifact is independent
   of the general theorem.

   `lem_onestage_final` (Step8) is the one-stage resolution lemma;
   `SgoThm.thm52` is the main theorem in full (side ≥ 5): Go's symmetry and
   the SGo / DSGo / k-DSGo simultaneizations realizing faithfulness
   radii 0, ∞, and exactly k; `spectrum_full` is the ℕ ⊔ {∞} spectrum
   corollary; `not_faithful_kp1` is the k-DSGo not-within-(k+1) witness;
   `lem_symmetric` is the symmetry of Sim(G) (SgoSim); `lem_dynamics_2`
   and `lem_dynamics_3` are the isomorphism invariance of the radii and
   of the spectrum (SgoDyn); `thm_zero` is the zero-in-the-spectrum
   theorem for the truncated universal simultaneization (SgoZero);
   `lem_familysymmetric` is the lemma that the SGo family are
   symmetric simultaneous combinatorial games; `lem_universal` is the
   lemma that Sim(G) is a simultaneization of G with ρ the identity,
   faithful at every legally obtainable state (SgoZero);
   `lem_bisimulation` is the bisimulation lemma (SgoBisim): the minimal
   quotient G/~ is a symmetric sequential game with the projection a
   bisimulation, bisimilar games have the same radius spectrum, over a
   minimal game the radius spectrum is the raw one, and the projection
   commutes with Sim; `thm_zero_radius` is the radius spectrum clause of
   the zero theorem (a conflict of non bisimilar outcomes; all turns
   commuting); `go_radius_spectrum_full` is the radius spectrum clause
   of the main theorem, under the hypothesis that Go is minimal;
   `go_minimal` is that hypothesis discharged — Lemma lem_gominimal, Go
   is minimal (SgoGoMin) — and `go_radius_spectrum` the clause in full:
   every element of ℕ ⊔ {∞} lies in the radius spectrum of Go.

   The game's rules (release 1.7; the paper has none of them). Life:
   `SgoLife.alive_white_run` — an alive set survives the other player moving
   alone — with `alive_white_turn`, `alive_black_turn`, the building lemmas
   `build`, `build_white`, the checker `aliveB_sound` and its examples.
   The converse: `SgoSolo.converse`, `converse_sgo`, `safe_iff_alive`(`_white`)
   — in a legal position without q-stones, a stone the other player alone
   never captures lies in an alive set. Checkmate never robs the defender:
   `SgoMate.noRob`(`_run`, `_safe`) without q-stones, `SgoMate.noRobQ`(`_run`)
   with them, for the points of alive sets; `SgoMateZ.noRobZ` for every safe
   stone of a clean zone (on `SgoZoneRun.zrun_agree`, `SgoSoloZ.zconverse`,
   `SgoSafeZ.zsafe_alive`); `SgoDeco.noRobZ_app` the same under the game's
   turns, with decoherence (`alive_deco`, `alive_white_run_app`,
   `zsafe_alive_app`). The areas: `SgoScore.score_app`, `SgoScore.mate_safe` —
   a checkmate never takes a win the defender could secure. The engine's side:
   `SgoSite.decohereC_eq`, `siteBlackRun_eq`, `siteWhiteRun_eq` (the game's
   turn, runnable) and `SgoAliveG.aliveG_max`, `aliveG_alive` (the largest
   alive set, computed as the engine computes it). -/
import Step8
import SgoThm
import SgoBisimThm
import SgoGoMin
import SgoLife
import SgoLifeEx
import SgoSolo
import SgoMate
import SgoMateQ
import SgoMateZ
import SgoDeco
import SgoScore
import SgoSite
import SgoAliveG
import SgoFrozen
import SgoCluster

#print axioms lem_onestage_final
#print axioms SgoThm.thm52
#print axioms SgoThm.spectrum_full
#print axioms SgoKWit.not_faithful_kp1
#print axioms SgoGames.lem_symmetric
#print axioms SgoGames.lem_dynamics_2
#print axioms SgoGames.lem_dynamics_3
#print axioms SgoGames.thm_zero
#print axioms SgoThm.lem_familysymmetric
#print axioms SgoGames.lem_universal
#print axioms SgoGames.lem_bisimulation
#print axioms SgoGames.thm_zero_radius
#print axioms SgoThm.go_radius_spectrum_full
#print axioms SgoGoMin.go_minimal
#print axioms SgoGoMin.go_radius_spectrum
#print axioms SgoLife.alive_white_turn
#print axioms SgoLife.alive_white_run
#print axioms SgoLife.alive_black_turn
#print axioms SgoLife.aliveB_sound
#print axioms SgoLife.twoHalves_taken
#print axioms SgoLife.twoRooms_alive
#print axioms SgoLife.bentThree_taken
#print axioms SgoLife.twoRings_taken
#print axioms SgoLife.plusAndEye_taken
#print axioms SgoLife.build
#print axioms SgoLife.build_white
#print axioms SgoSolo.exists_min
#print axioms SgoSolo.Min.two_thin
#print axioms SgoSolo.converse
#print axioms SgoSolo.converse_sgo
#print axioms SgoSolo.safe_iff_alive
#print axioms SgoSolo.safe_iff_alive_white
#print axioms SgoMate.nest
#print axioms SgoMate.noRob
#print axioms SgoMate.noRob_run
#print axioms SgoMate.noRob_safe
#print axioms SgoMate.adjI_par
#print axioms SgoMate.nestQ
#print axioms SgoMate.noRobQ
#print axioms SgoMate.noRobQ_run
#print axioms SgoZone.ZoneMove.resolve_w
#print axioms SgoZoneRun.zrun_agree
#print axioms SgoSoloZ.zconverse
#print axioms SgoSafeZ.zsafe_alive
#print axioms SgoMateZ.BInv.run
#print axioms SgoMateZ.noRobZ
#print axioms SgoDeco.alive_deco
#print axioms SgoDeco.alive_white_run_app
#print axioms SgoDeco.zsafe_alive_app
#print axioms SgoDeco.noRobZ_app
#print axioms SgoScore.board_conn
#print axioms SgoScore.score_app
#print axioms SgoScore.mate_safe
#print axioms SgoSite.decohereC_eq
#print axioms SgoSite.siteBlackRun_eq
#print axioms SgoSite.siteWhiteRun_eq
#print axioms SgoAliveG.aliveG_max
#print axioms SgoAliveG.aliveG_alive
#print axioms SgoFrozen.frozen_run
#print axioms SgoFrozen.score_frz
#print axioms SgoFrozen.mate_safe_frz
#print axioms SgoCluster.cluster_run
#print axioms SgoCluster.score_clu
#print axioms SgoCluster.mate_safe_clu
