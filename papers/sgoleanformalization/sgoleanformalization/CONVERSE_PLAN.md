# The converse of the life theorem: plan and status

Working notes for SgoSolo.lean (not part of the release). The user asked for the proof in Lean,
conceptual, and said "proceed independently" (2026-11-30).

## Statement

Setting: a *position* = a legal display without q-stones (`Pos`: WFD, IsClassical, IsLegal).
White moves alone by the classical move `goMoveN n A .w i` (place; remove black components without
liberty; then remove the white component of the stone if it has no liberty). On such positions this
IS the SGo turn with Black passing (`onestage_right`, SgoStage1), up to stamps (`SameCells`).

Theorem (to prove). Let A be a position. There are a position Q with `Reach A Q` and a labelling H
with `Alive A (black stones of Q) H` (SgoLife.Alive). So: every black stone of A lies in an alive set
of A, or is captured by White alone; and White can capture all the others at once.

## Proof (extremal position)

measure(Q) = #black * (n*n+1) + (n*n - #white). `exists_min`: a reachable Q with `Min Q`
(no reachable position has smaller measure). DONE (stage 1).

1. No capture from Q: a reachable position with fewer black stones has smaller measure.
   So for every reachable Q': count b Q' = count b Q, and the black stones are the same.
2. Every move of White in Q is a self-capture (else +1 white stone, same black: smaller measure).
   So for every empty y of Q: all neighbours of y are stones; every white group next to y has y
   as its only liberty. Every white group has exactly one liberty: its *root*.
3. Region of an empty y: R_y = {y} + the white stones whose root is y. It is closed: a neighbour
   of a cell of R_y is black or in R_y. Regions of different empty cells are disjoint.
4. y is a *thin* liberty of a black chain c: y is next to c, and every white stone with root y is
   next to c.
5. Swap. Let y be empty in Q (Min) and x a white stone with root y. Then White can reach Q' with
   the same stones except: y is white, x is empty. (Play y: R_y empties. Then play the cells of
   R_y other than x in any order: every white group inside has a liberty, because R_y is connected
   and x stays empty; a capture of black would contradict Min.) Q' has the same counts, so Q' is Min.
   Regions of the other empty cells are unchanged.
6. Let c be a black chain of Q. Induction on the number of non-thin liberties of c, over Min
   positions: c has two thin liberties. If y is a non-thin liberty, x a white stone with root y not
   next to c: swap; c has one liberty less, the other regions are the same. If all liberties are
   thin: c has a liberty (legal); if only one, White plays it and captures c: contradiction.
7. Labelling on Q: H e = root(e)+1 for e empty or white (root of an empty cell = itself).
   Then `Alive Q black H`: holes closed (3), hold empty or white, have an empty cell; each black
   component has two labels whose cells are all next to it (6).
8. Transfer to A: black stones of Q are black in A (same chains). A hole cell of Q that is black
   in A would be next to the chain (thin), hence in the chain: so hole cells are empty or white in
   A. A hole with no empty cell in A would be white stones without liberty in A: A is legal.
   Hence `Alive A black(Q) H`.
9. Bridge to SGo: `onestage_right` turns a classical run into a run of `resolveTurn` with Black
   passing, same cells. Other colour: `swapD`.

## Lean stages

- [x] Stage 1: Pos, Step, Reach, count, measure, Min, exists_min, Min.of_reach. (SgoSolo.lean)
- [x] Stage 2: reading one move: kinds of placedN / afterCapN / the result; black stones only
      disappear; counts; "free move" (no capture, a liberty: result = placed) and "self-capture"
      (no capture, no liberty: result = own group removed).
- [x] Stage 3: Min structure (1, 2, 3): no capture; every empty cell is a self-capture point;
      roots; closed regions.
- [x] Stage 4: swap (5) and its transfer.
- [x] Stage 5: two thin liberties (6); Alive on Q (7); transfer to A (8).
- [x] Stage 6: final theorems; bridge to resolveTurn; White/Black symmetry.

## Useful existing lemmas

goMoveN, placedN, deadOppN, afterCapN, ownCompN, suicideN, erasedN (SgoLemma);
afterCapN_get, erasedN_get (Infra2); mem_deadOppN_iff (Step0); goMoveN_classical, goMoveN_legal,
kindAt_standing, goMoveN_empty_at (Infra6); SgoSwap.afterCapN_size / erasedN_size;
componentD_mem_iff, ConnK (refl/step), ConnK_trans, ConnK_symm, ConnK_transport,
componentD_transport, componentD_eq_mem, componentD_maximal, componentD_kind, componentD_mem_self,
noLibD_eq_false_iff, noLibD_congr; SgoLife: mem_allIdx, kind_set_self, kind_set_ne, get_oob,
occ_false_of_kind, kind_of_get, kind_none_of_get, alive_congr, pre_congr.
Core-Lean only (no Mathlib): no push_neg / by_contra / set; use Classical.byContradiction,
Classical.not_forall, by_cases, omega.
Build: cd /home/claude/sgolean && PATH=/home/claude/lean4/bin:$PATH lake env lean SgoSolo.lean

## Status (2026-11-30)

All stages done in SgoSolo.lean: `safe_iff_alive`, `converse_sgo`, `converse`, `safe_iff_alive_white`.
No sorry; axioms propext, Classical.choice, Quot.sound. Registered in lakefile.toml, Sgolean.lean, Audit.lean
(cloud copy only; not in the user's hosted release 1.6).
Open: q-stones and standoffs (the converse is false there); the least areas 8/10/12 (enumeration only).
