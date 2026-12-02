/- SgoLifeEx.lean — two positions for SgoLife, away from the edge.

   A connected set of black stones and q-stones whose graph has two
   cycles around two holes need not be alive. `twoRings_taken`: the
   cycles are joined by a q-stone. `plusAndEye_taken`: one black group,
   no q-stone, but one hole has an intersection that is not adjacent to
   the group. In both White alone takes every black stone. The proofs
   are evaluations of resolveTurn in the kernel. -/
import SgoLife

open SgoGo SgoDisplay SgoInv SgoLife

namespace SgoLife

/-- Two black rings, each around one eye (22 and 26), joined by a
    q-stone (24). The black stones and the q-stone form a connected
    graph with two cycles. -/
def twoRings : Display 7 :=
  ofRows 7 [".......", "WWWWWWW", "BBBWBBB", "B.BqB.B", "BBBWBBB", "WWWWWWW",
    "......."]

/-- White alone takes both rings: the eye 22 on turn 2 (the ring is
    captured and the q-stone turns white), the eye 26 on turn 3. -/
theorem twoRings_taken :
    kindAt (resolveTurn twoRings 2 none (some 22)) 14 = none ∧
    kindAt (resolveTurn twoRings 2 none (some 22)) 24 = some .w ∧
    kindAt (resolveTurn (resolveTurn twoRings 2 none (some 22)) 3 none (some 26)) 18
      = none := by
  decide

/-- One black group, no q-stone, with two holes inside it: a hole of
    five intersections (the center 16 and its four neighbors) and the
    eye 19. As a complex the group has first Betti number two. The
    center 16 is not adjacent to the group. -/
def plusAndEye : Display 7 :=
  ofRows 7 ["BBBBBBB", "BB.BBBB", "B...B.B", "BB.BBBB", "BBBBBBB", "WWWWWWW",
    "......."]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- White alone takes it in five turns: the four neighbors of the
    center, which stays his liberty, then the eye. The stone 0 is gone,
    and with it the group, which is one component. -/
theorem plusAndEye_taken :
    kindAt (whiteRun plusAndEye 2 [some 9, some 23, some 15, some 17, some 19]) 0
      = none := by
  decide

end SgoLife
