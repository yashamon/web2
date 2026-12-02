# SgoMateZ — checkmate never robs the defender, in a clean zone (plan)

Goal: close the last gap of the checkmate count (rule 6.4 of the app). Proved so far:
`SgoMate.noRobQ` / `noRobQ_run` (any board size, q-stones allowed): a point of an alive set of the
defender, after any run of his alone, lies in an open zone. Missing: a stone that is **safe** (the
attacker alone never captures it) but in **no alive set**. With q-stones, or groups standing without
liberties, such stones exist. The count now gives every zone holding a q-stone or a chain without
liberties to the defender ("unclean"). Remaining claim, for a clean zone:

**noRobZ.** D: the count position (WFD, stamps below t, t ≥ 1). A: alive for White (attacker) on D,
S its white stones. Z = Reg n S p0, clean on D: no q-stone in Z, every chain meeting Z has a liberty.
Black (defender) runs alone from D to P. A black stone p ∈ Z of P that every White run from P leaves
black lies in an open zone: `Open D S p`.

## The mathematics

1. **The zone is sealed.** The neighbors of Z outside Z are stones of S. A chain of S has a liberty in
   each of its two holes (SgoLife: alive, `room`, `bholes`). Holes of S meet Z in at most one hole
   piece: a hole piece touching Z, with no q-stone of A next to it (Z clean), is all of Z. So every
   chain of S has a liberty outside Z, in a hole that no move inside Z touches.
2. **Plain Go inside.** On any display, a turn of one player with a move in a clean sealed zone acts
   on Z as the classical move `goMoveN` (place; capture the opposing chains of Z next to the move
   left without liberty; else a suicide takes the mover's chain); Z stays clean; points of Z do not
   change when the move is outside Z or a pass. The rest of the board may hold anything (q-stones,
   standoffs): later stages and capture rounds find no chain of Z without liberty, and chains through
   S always have one.
3. **Black's run** keeps Z clean, A alive with its holes (SgoLife.alive_white_run), S white.
4. **White restricted to Z.** If p survives every White run, it survives every run with moves in Z
   only. During such runs the chains of S keep their liberties outside Z (1), so (2) applies.
5. **Safe in Z is alive (relativized SgoSolo).** On a display with a clean sealed zone Z, a black
   stone of Z that survives every White run inside Z lies in an alive set of Black whose holes lie in
   Z. The proof of SgoSolo.converse relativized: the measure counts the stones of Z; White moves in Z
   only; a white chain joined to S never self-captures (it has a liberty outside Z), so in a minimal
   position no empty point of Z is next to one; the rest as in SgoSolo (roots, regions, swaps, thin
   liberties, two thin liberties per black group).
6. **Glue.** (5) gives F alive on P with p ∈ F; A alive on P (3) and S white there; `noRobQ` gives
   `Open D S p`.

## Milestones (files) — ALL DONE (2026-12-01), standard axioms, no sorry

- **M1 SgoZoneTurn.lean** — (2): one turn seen from a clean zone. `resolve_pass`,
  `resolve_outside_b/w`, `ZoneMove.resolve_b/w` with `round_get` (exactly the `Removed` stones go)
  and `round_clean`.
- **M2 SgoZoneRun.lean** — (2), (4): `Wall`, `ZInv`; `conn_transfer`, `exits_iff`, `comp_iff`,
  `noLib_agree`, `removed_iff`; `turn_agree`, `ZInv.turn` (the wall chains keep their stones and a
  liberty outside Z: `stages_clean` on the chain and the liberty); `zrun_agree`: White's runs in Z
  act alike on Z on two displays that agree on Z. Black's run (3) is in SgoMateZ (`BInv.run`).
- **M3 SgoSoloZ.lean** — (5), classical: `ZPos` (a position; no black outside Z; Z sealed by white
  stones; a white chain outside Z has a liberty outside Z); `ZStep.out` (a move in Z never changes
  the outside); `ZMin.only_lib`, `ZMin.region_in` (regions lie in Z), `lib_in`; the rest of
  SgoSolo with moves in Z; `zconverse`, `zsafe_or_captured` (holes in Z).
  **SgoSafeZ.lean** — (5) on any display: `cleanD` (Z and the wall chains kept, the rest emptied)
  is a `ZPos` (`clean_zpos`); safety moves to it by `zrun_agree` and `SgoSolo.run_sgo`; the alive
  set moves back (`alive_transfer`). `zsafe_alive`.
- **M4 SgoMateZ.lean** — (1), (3), (6): `hole_const`, `wall_libs` (a chain of A has empty
  neighbors in two holes, one outside the zone), `BInv.run` (Black's run keeps A alive, S white,
  the zone clean), **`noRobZ`**. Audit lines added; app rule 6.4b updated.

Board size: every statement is for every n (19×19 included). No exhaustion is used.

The score-level step is in SgoScore.lean (below). Not in Lean: the correspondence of the app's code
(mate.js, life.js, C++ mateCount) with these definitions, which is tested, not proved.

## The app's decoherence (2026-12-01): SgoDeco.lean — DONE

The app ends every turn with its rule 5.5 (`decohere`: a q-group without liberties, next to stones of
one color only, none of them in a chain without liberties, takes that color; stamps kept). Proved:
`alive_deco` (an alive set stays alive with the same holes), `alive_white_run_app` (life under the
app's runs), `zsafe_alive_app`, `noRobZ_app` (checkmate never robs the defender, every turn of both
runs ending with the step). The app's suicide clause needs nothing: it acts only in a conflict, and
in these runs one player always passes.

## The score (2026-12-01): SgoScore.lean — DONE

The last step of rule 6.4a, from stones to areas. O: the points of the zones the count gives the
defender whole; assumed a union of zones holding every open or unclean zone. Black runs alone (the
app's turns); his stones that White alone could capture come off (`endApp`); areas as in 6.2
(`area`: stones, and empty regions next to one color only; q-stones count for neither).
`score_app`: Black's area ≤ |O|, White's ≥ n*n − |O|. `mate_safe`: if the count gives Black at
least |O| and White at most n*n − |O|, and White wins the count, White wins at the end. Used:
`noRobZ_app` (safe black stones of clean zones are in open zones), `BInv.run_app` (a zone outside O
stays clean), `board_conn` (the board is connected: an empty region touches a stone). Assumed: the
attacker's alive set has a stone (else the count opens the whole board on the app's boards: more
than twelve inner points).

## The site's turn, runnable (2026-12-01): SgoSite.lean, TestSite.lean — DONE

`resolveTurnSite`: the paper's stages (rule D) with the site's suicide clause at a conflict
(`conflictKindSite`: a classical suicide for exactly one player places the other's stone) and the
decoherence at the end (`decohereC`, runnable; `decohereC_eq`: it is SgoDeco.decohere). A turn in
which one player passes is SgoDeco's turn (`site_solo_b/w`), so `siteBlackRun = appBlackRun` and
`siteWhiteRun = appWhiteRun`: the checkmate theorems speak of the site's turns. TestSite.lean:
748 games from the app's engine (3x3, 4x4, 5x5; 12,969 turns; the clause 1,492 times, the
decoherence 182 q-stones) replayed by `resolveTurnSite` (`site_sheet`, native_decide). The same
sheet is a test of the engine (sgo-app engine/tests/lean_sheets.rs), with the paper's sheets
(TestsD, TestSerial) — the display rules and the trainer's fast position both pass them.

## The largest alive set, computed (2026-12-01): SgoAliveG.lean, TestAlive.lean — DONE

`aliveG`: the engine's pruning as a function the kernel runs (start from every black stone and
q-stone; drop a chain without two good holes all of whose points touch it, and a q-stone not
closed or held; repeat until a round changes nothing). A good hole is a region (SgoMate.Reg) of the
points outside the set: empty points and white stones only, an empty point among them.
`aliveG_max`: every alive set (SgoLife.Alive) lies inside it. `aliveG_alive`: it is alive, its
holes labeled by their regions. So it is the largest alive set: the count's attacker set is alive
(as SgoScore needs), and the count's fillings find every alive stone of the defender. TestAlive.lean:
222 positions (5x5, 6x6, 7x7) where the engine's sets (Rust fast::alive_set; the app's life.js,
engine tests and test/life.node.cjs) equal `aliveG` for both colors (native_decide).
Not yet in Lean: the count's zone search itself (pairs of far eye points, then every subset of up
to twelve inner points, else open) — argued sound in rule 6.4d; the count's code ↔ Lean is tested.
