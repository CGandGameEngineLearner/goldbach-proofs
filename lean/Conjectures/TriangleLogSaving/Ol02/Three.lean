import Conjectures.TriangleLogSaving.Ol02.Select
import Conjectures.TriangleLogSaving.Ol02.Graph0
import Conjectures.TriangleLogSaving.Ol02.Graph1
import Conjectures.TriangleLogSaving.Ol02.Graph2
import Conjectures.TriangleLogSaving.Ol02.Graph3
import Conjectures.TriangleLogSaving.Ol02.Graph4
import Conjectures.TriangleLogSaving.Ol02.Graph5
import Conjectures.TriangleLogSaving.Ol02.Graph6
import Conjectures.TriangleLogSaving.Ol02.Graph7
import Conjectures.TriangleLogSaving.Ol02.Graph8
import Conjectures.TriangleLogSaving.Ol02.Graph9
import Conjectures.TriangleLogSaving.Ol02.Graph10
import Conjectures.TriangleLogSaving.Ol02.Graph11
import Conjectures.TriangleLogSaving.Ol02.Graph12
import Conjectures.TriangleLogSaving.Ol02.Graph13
import Conjectures.TriangleLogSaving.Ol02.Graph14
import Conjectures.TriangleLogSaving.Ol02.Graph15
import Conjectures.TriangleLogSaving.Ol02.Graph16
import Conjectures.TriangleLogSaving.Ol02.Graph17
import Conjectures.TriangleLogSaving.Ol02.Graph18
import Conjectures.TriangleLogSaving.Ol02.Graph19
import Conjectures.TriangleLogSaving.Ol02.Graph20
import Conjectures.TriangleLogSaving.Ol02.Edges00
import Conjectures.TriangleLogSaving.Ol02.Edges01
import Conjectures.TriangleLogSaving.Ol02.Edges02
import Conjectures.TriangleLogSaving.Ol02.Edges03
import Conjectures.TriangleLogSaving.Ol02.Edges04
import Conjectures.TriangleLogSaving.Ol02.Edges05
import Conjectures.TriangleLogSaving.Ol02.Edges06

namespace Trip
set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
lemma allThird : Ready allpacks := by
  refine ⟨cov,incl,checkSeeds,?_,?_,?_⟩
  · unfold allpacks
    refine all_of_head graph0 ?_
    refine all_of_head graph1 ?_
    refine all_of_head graph2 ?_
    refine all_of_head graph3 ?_
    refine all_of_head graph4 ?_
    refine all_of_head graph5 ?_
    refine all_of_head graph6 ?_
    refine all_of_head graph7 ?_
    refine all_of_head graph8 ?_
    refine all_of_head graph9 ?_
    refine all_of_head graph10 ?_
    refine all_of_head graph11 ?_
    refine all_of_head graph12 ?_
    refine all_of_head graph13 ?_
    refine all_of_head graph14 ?_
    refine all_of_head graph15 ?_
    refine all_of_head graph16 ?_
    refine all_of_head graph17 ?_
    refine all_of_head graph18 ?_
    refine all_of_head graph19 ?_
    refine all_of_head graph20 ?_
    refine all_of_head graph21 ?_
    refine all_of_head graph22 ?_
    refine all_of_head graph23 ?_
    refine all_of_head graph24 ?_
    refine all_of_head graph25 ?_
    refine all_of_head graph26 ?_
    refine all_of_head graph27 ?_
    refine all_of_head graph28 ?_
    refine all_of_head graph29 ?_
    refine all_of_head graph30 ?_
    refine all_of_head graph31 ?_
    refine all_of_head graph32 ?_
    refine all_of_head graph33 ?_
    refine all_of_head graph34 ?_
    refine all_of_head graph35 ?_
    refine all_of_head graph36 ?_
    refine all_of_head graph37 ?_
    refine all_of_head graph38 ?_
    refine all_of_head graph39 ?_
    refine all_of_head graph40 ?_
    rfl
  · intro z hz
    apply middle_all
    interval_cases z
    · exact split_test 248 mx0p0 (split_test 248 mx0p1 (split_test 248 mx0p2 (mx0p3)))
    · exact mx1p0
    · exact mx2p0
    · exact split_test 248 mx3p0 (split_test 248 mx3p1 (split_test 248 mx3p2 (mx3p3)))
    · exact split_test 248 mx4p0 (split_test 248 mx4p1 (split_test 248 mx4p2 (mx4p3)))
    · exact mx5p0
    · exact mx6p0
    · exact split_test 248 mx7p0 (split_test 248 mx7p1 (mx7p2))
  intro z hz
  interval_cases z
  · exact isol0
  · exact isol1
  · exact isol2
  · exact isol3
  · exact isol4
  · exact isol5
  · exact isol6
  · exact isol7

open OE Slice Paired
lemma throughThree (c : lastCases) : nextCases := by
  intro U p h g q
  by_cases b : Full U
  · exact c _ p h g b
  exact rank_three allThird p h g q b
end Trip
