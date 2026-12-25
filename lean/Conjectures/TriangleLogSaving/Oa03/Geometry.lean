import Conjectures.TriangleLogSaving.Oa03.Adj

open Finset WOa01
namespace WOa03

def keys : List (ℕ × ℕ) := [(42508,0),(42066,1),(101562,2),(75706,3),(166214,4),(255498,5),(131684,6),(353540,7),(240366,8),(268804,9),(201814,10),(234610,11),(178308,12),(260384,13),(110272,14),(113714,15),(136580,16),(331838,17),(173412,18),(61046,19),(294274,20),(204872,21),(139542,22),(144234,23),(145250,24),(180688,25),(123780,26),(287474,27),(2,28),(6,29),(14,30),(50,31),(62,32),(86,33),(162,34),(182,35),(222,36),(338,37),(366,38),(422,39),(578,40),(614,41),(686,42),(882,43),(926,44),(1152,45),(1202,46),(1458,47),(1514,48),(1800,49),(1862,50),(2178,51),(2246,52),(2592,53),(2666,54),(3042,55),(3122,56),(3528,57),(3614,58),(4050,59),(4142,60),(4608,61),(4706,62),(5202,63),(5306,64),(5832,65),(5942,66),(6498,67),(6614,68),(7200,69),(7322,70),(7938,71),(8066,72),(8712,73),(8846,74),(9522,75),(9662,76),(10368,77),(10514,78),(12344,79),(17876,80),(11862,81),(16700,82),(12356,83),(12840,84),(19284,85),(18838,86),(20722,87),(32440,88),(22564,89),(29060,90),(22178,91),(28132,92),(23846,93),(24884,94),(25708,94),(25546,95),(24722,95),(49446,96),(61774,97),(29984,98),(32512,99),(59402,100),(60826,101),(54846,102),(71828,103),(85756,104),(86772,105),(88882,106),(84510,107),(99900,108),(79052,109),(52454,110),(61098,111),(61320,112),(139318,113),(25034,114),(66122,115),(56666,116),(50920,117),(35390,118),(73720,119),(74534,120),(50894,121),(35494,122),(38096,123),(28820,124),(63342,125),(42204,126),(56048,127),(53178,128),(97376,129),(25316,130),(20362,131),(53150,132),(43082,133),(62306,134),(34988,135),(92502,136),(62058,137),(28100,138),(31790,138),(27432,138),(31122,138),(40154,138),(43844,138),(71490,138),(75180,138),(62114,139),(81228,140),(77538,140),(81896,140),(78206,140),(69174,140),(65484,140),(37838,140),(34148,140),(98066,141),(35642,142),(30726,143),(32422,144),(47488,145),(34592,146),(20808,147),(59624,148),(41822,149),(20860,150),(57910,151),(78900,152),(26222,153),(29582,154),(35032,155),(24708,156),(54116,157),(53864,158),(38012,159),(21740,160),(38268,161),(35512,162),(40252,163),(38948,164),(59234,165),(65578,166),(69884,167),(39362,168),(57422,169),(74264,170),(32478,171),(53208,172),(22488,173),(20918,174),(38396,175),(40630,175),(45298,175),(47532,175),(67258,176),(65024,176),(60356,176),(58122,176),(90632,177),(67408,178)]

def tag (u : Finset ℕ) := ((keys.find? (fun p => p.1 == ∑ x ∈ u, (x*x+x))).getD (0,0)).2
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 32768 in
lemma tags : ∀ i ∈ I, ∀ u ∈ alt i, tag u = i := by decide +kernel

lemma alt_mem (z : Z) (hz : z ∈ pool) (i : ℕ) : tab z i ∈ alt i := by
  simp only [pool,mem_product] at hz
  obtain ⟨u,hu,eu⟩ := mem_toFinsetSet hz.1
  obtain ⟨v,hv,ev⟩ := mem_toFinsetSet hz.2.1
  obtain ⟨w,hw,ew⟩ := mem_toFinsetSet hz.2.2
  unfold tab alt
  split_ifs
  · exact List.mem_map.mpr ⟨u,hu,eu⟩
  · exact List.mem_map.mpr ⟨u,hu,by rw [eu]⟩
  · exact List.mem_map.mpr ⟨v,hv,ev⟩
  · exact List.mem_map.mpr ⟨v,hv,by rw [ev]⟩
  · exact List.mem_map.mpr ⟨w,hw,ew⟩
  · exact List.mem_map.mpr ⟨w,hw,by rw [ew]⟩
  · exact List.mem_cons_self

lemma mass (u : Finset ℕ) (hu : u ⊆ D) (w : W) :
    lin u w = (∑ x ∈ D, w x) - 2 * ∑ x ∈ u, w x := by
  have he : D.filter (fun x => x ∈ u) = u := by
    ext x; rw [mem_filter]; exact ⟨And.right,fun h => ⟨hu h,h⟩⟩
  conv_rhs => rhs; rhs; rw [← he, sum_filter]
  rw [mul_sum,← sum_sub_distrib]; unfold lin
  refine sum_congr rfl fun x _ => ?_; split <;> ring

lemma strict_mass (w : W) (hw : ∀ x ∈ D, 0 < w x) (u v : Finset ℕ) (hv : v ⊆ D)
    (hs : u ⊆ v) (hne : u ≠ v) : (∑ x ∈ u, w x) < ∑ x ∈ v, w x := by
  have he : ∃ x ∈ v, x ∉ u := by
    by_contra! h; exact hne (Subset.antisymm hs h)
  obtain ⟨x,hx,hn⟩ := he
  rw [← sum_sdiff hs]
  have hp : 0 < ∑ x ∈ v \ u, w x := sum_pos (fun y hy => hw y (hv (mem_sdiff.mp hy).1))
    ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
  exact lt_add_of_pos_left _ hp

lemma mateDisj (z : Z) {i j : ℕ} (h : mates i j = true) : Disjoint (tab z i) (tab z j) := by
  simp only [mates,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩ <;> simp [tab] <;> exact Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
lemma edge (z : Z) (hz : z ∈ pool) (w : W) (hw : ∀ x ∈ D, 0 < w x)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hlt : i < j)
    (zi : lin (tab z i) w = 0) (zj : lin (tab z j) w = 0) : j ∈ nb i := by
  have ui := alt_mem z hz i; have uj := alt_mem z hz j
  obtain ⟨si,ci⟩ := small i hi _ ui; obtain ⟨sj,cj⟩ := small j hj _ uj
  have hn : tab z i ≠ tab z j := by
    intro h; apply hlt.ne; rw [← tags i hi _ ui,← tags j hj _ uj] -- compare the tags
    exact congrArg tag h
  rw [mass _ si] at zi; rw [mass _ sj] at zj
  have hd : ¬ Disjoint (tab z i) (tab z j) := by
    intro h
    have ss := union_subset si sj
    have ne : tab z i ∪ tab z j ≠ D := by
      intro e; have t := card_union_le (tab z i) (tab z j); rw [e] at t
      have n : D.card = 171 := card_range _; omega
    have hh := strict_mass w hw _ _ (Subset.refl D) ss ne
    rw [sum_union h] at hh; linarith only [zi,zj,hh]
  have hr := List.all_eq_true.mp rowCert i (List.mem_range.mpr (mem_range.mp hi))
  unfold rowCheck at hr
  have h := List.all_eq_true.mp hr j (List.mem_range.mpr (mem_range.mp hj))
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  rcases h with ((h | h) | h) | h
  · exact False.elim ((not_le.mpr hlt) h)
  · exact False.elim (hd (mateDisj z h))
  · exact h
  · have h' := List.all_eq_true.mp (List.all_eq_true.mp h _ ui) _ uj
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h'
    rcases h' with (h' | h') | h'
    · exact False.elim (hd h')
    · have hh := strict_mass w hw _ _ sj h' hn; linarith only [zi,zj,hh]
    · have hh := strict_mass w hw _ _ si h' hn.symm; linarith only [zi,zj,hh]

end WOa03
