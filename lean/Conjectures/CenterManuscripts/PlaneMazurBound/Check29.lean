import Conjectures.CenterManuscripts.PlaneMazurBound.Modulo29

namespace X29.Ar
private def both (f : Bool → Bool) := f false && f true
private def each (f : Bits → Bool) :=
  both fun a => both fun b => both fun c => both fun d => both fun e => both fun g =>
    f ((a,b,c),(d,e,g))
private def tags (f : Tag → Bool) :=
  both fun a => both fun b => both fun c => both fun d => f (a,b,c,d)

private theorem pass {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  rw [both,Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem each_pass {f : Bits → Bool} (h : each f = true) (b : Bits) : f b = true :=
  pass (pass (pass (pass (pass (pass h b.1.1) b.1.2.1) b.1.2.2) b.2.1) b.2.2.1) b.2.2.2

private theorem tags_pass {f : Tag → Bool} (h : tags f = true) (b : Tag) : f b = true :=
  pass (pass (pass (pass h b.1) b.2.1) b.2.2.1) b.2.2.2

private def sameUnit (p q : Tag) (u : Bits) : Prop :=
  scale 2 (prod (signs p) (signs q)) = scale 2 (sqr (vbit u)) → p = q
private instance (p q : Tag) (u : Bits) : Decidable (sameUnit p q u) := by
  unfold sameUnit; infer_instance

set_option maxHeartbeats 12000000 in
private theorem unit_table :
    (tags fun p => tags fun q => each fun u => decide (sameUnit p q u)) = true := by
  decide +kernel

theorem distinguish (p q : Tag) (u : Bits)
    (h : scale 2 (prod (signs p) (signs q)) = scale 2 (sqr (vbit u))) : p = q :=
  (of_decide_eq_true (each_pass (tags_pass (tags_pass unit_table p) q) u) : sameUnit p q u) h

def high (p : Tag) (w : R8) : Prop :=
  w = vals (decA w) (decB w) (decC w) → answer p (decA w) (decB w) (decC w)
private instance (p : Tag) (w : R8) : Decidable (high p w) := by unfold high; infer_instance

private def row (p : Tag) (u : Bits) : Bool :=
  if low (prod (label p) (sqr (vbit u))) then
    each fun v => decide (high p (prod (label p) (sqr (bits u v))))
  else true

private def slice0000 (a b c : Bool) :=
  both fun d => both fun e => both fun g => row (false,false,false,false) ((a,b,c),d,e,g)

set_option maxHeartbeats 6000000 in
private theorem cut0000000 : slice0000 false false false = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut0000001 : slice0000 false false true = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut0000010 : slice0000 false true false = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut0000011 : slice0000 false true true = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut0000100 : slice0000 true false false = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut0000101 : slice0000 true false true = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut0000110 : slice0000 true true false = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut0000111 : slice0000 true true true = true := by
  decide +kernel

private theorem cases0000 : each (row (false,false,false,false)) = true := by
  change (both fun a => both fun b => both fun c => slice0000 a b c) = true
  simp only [both,Bool.and_eq_true]
  exact ⟨⟨⟨cut0000000, cut0000001⟩, ⟨cut0000010, cut0000011⟩⟩, ⟨⟨cut0000100, cut0000101⟩, ⟨cut0000110, cut0000111⟩⟩⟩

set_option maxHeartbeats 10000000 in
private theorem cases0001 : each (row (false,false,false,true)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases0010 : each (row (false,false,true,false)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases0011 : each (row (false,false,true,true)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases0100 : each (row (false,true,false,false)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases0101 : each (row (false,true,false,true)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases0110 : each (row (false,true,true,false)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases0111 : each (row (false,true,true,true)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases1000 : each (row (true,false,false,false)) = true := by
  decide +kernel

private def slice1001 (a b c : Bool) :=
  both fun d => both fun e => both fun g => row (true,false,false,true) ((a,b,c),d,e,g)

set_option maxHeartbeats 6000000 in
private theorem cut1001000 : slice1001 false false false = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut1001001 : slice1001 false false true = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut1001010 : slice1001 false true false = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut1001011 : slice1001 false true true = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut1001100 : slice1001 true false false = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut1001101 : slice1001 true false true = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut1001110 : slice1001 true true false = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem cut1001111 : slice1001 true true true = true := by
  decide +kernel

private theorem cases1001 : each (row (true,false,false,true)) = true := by
  change (both fun a => both fun b => both fun c => slice1001 a b c) = true
  simp only [both,Bool.and_eq_true]
  exact ⟨⟨⟨cut1001000, cut1001001⟩, ⟨cut1001010, cut1001011⟩⟩, ⟨⟨cut1001100, cut1001101⟩, ⟨cut1001110, cut1001111⟩⟩⟩

set_option maxHeartbeats 10000000 in
private theorem cases1010 : each (row (true,false,true,false)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases1011 : each (row (true,false,true,true)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases1100 : each (row (true,true,false,false)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases1101 : each (row (true,true,false,true)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases1110 : each (row (true,true,true,false)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cases1111 : each (row (true,true,true,true)) = true := by
  decide +kernel

private theorem classify_table : (tags fun p => each (row p)) = true := by
  simp only [tags,both,Bool.and_eq_true]
  exact ⟨⟨⟨⟨cases0000, cases0001⟩, ⟨cases0010, cases0011⟩⟩, ⟨⟨cases0100, cases0101⟩, ⟨cases0110, cases0111⟩⟩⟩, ⟨⟨⟨cases1000, cases1001⟩, ⟨cases1010, cases1011⟩⟩, ⟨⟨cases1100, cases1101⟩, ⟨cases1110, cases1111⟩⟩⟩⟩

theorem classify_row (p : Tag) (u v : Bits)
    (hc : low (prod (label p) (sqr (vbit u)))) :
    high p (prod (label p) (sqr (bits u v))) := by
  have h := each_pass (tags_pass classify_table p) u
  rw [row,if_pos hc] at h
  exact of_decide_eq_true (each_pass h v)

private theorem scA (w : R8) : decA (scale 2 w) = 2*decA w := by
  simp only [scale,scale3,decA]; ring
private theorem scB (w : R8) : decB (scale 2 w) = 2*decB w := by
  simp only [scale,scale3,decB]; ring
private theorem scC (w : R8) : decC (scale 2 w) = 2*decC w := by
  simp only [scale,scale3,decC]; ring

private theorem low_criterion (w : R8) (a b c : Z) (h : scale 2 w = scale 2 (vals a b c))
    (hp : ¬(evenZ a ∧ evenZ b ∧ evenZ c)) : low w := by
  have ha := congrArg decA h
  have hb := congrArg decB h
  have hc := congrArg decC h
  obtain ⟨A,B,C⟩ := decode a b c
  rw [scA,scA,A] at ha
  rw [scB,scB,B] at hb
  rw [scC,scC,C] at hc
  refine ⟨?_, ?_⟩
  · rw [h,vals_scale,vals_scale,ha,hb,hc]
  · have ev (x y : Z) (he : 2*x=2*y) (hx : evenZ x) : evenZ y := by
      unfold evenZ at *
      linear_combination hx - 2*he
    rintro ⟨x,y,z⟩
    exact hp ⟨ev _ _ ha x, ev _ _ hb y, ev _ _ hc z⟩

theorem classify (p : Tag) (x : R8) (a b c : Z)
    (hp : ¬(evenZ a ∧ evenZ b ∧ evenZ c))
    (he : vals a b c = prod (label p) (sqr x)) : answer p a b c := by
  obtain ⟨u,v,w,rfl⟩ := witness x
  rw [sqr_lift] at he
  have h : scale 2 (prod (label p) (sqr (vbit u))) = scale 2 (vals a b c) := by
    rw [he,scale_prod,scale_prod,sqr_low]
  have t := classify_row p u v (low_criterion _ a b c h hp)
  obtain ⟨A,B,C⟩ := decode a b c
  unfold high at t
  rw [← he,A,B,C] at t
  exact t rfl

theorem distinguish_all (p q : Tag) (x : R8)
    (h : prod (signs p) (signs q) = sqr x) : p = q := by
  obtain ⟨u,v,w,rfl⟩ := witness x
  apply distinguish p q u
  rw [h,sqr_lift,sqr_low]

private theorem signs_inv : ∀ a b c : Z,
    (goodZ (-a) (-b) (-c) → goodZ a b c) ∧
    (badZ (-a) (-b) (-c) → badZ a b c) ∧
    (¬(evenZ a ∧ evenZ b ∧ evenZ c) → ¬(evenZ (-a) ∧ evenZ (-b) ∧ evenZ (-c))) := by
  decide +kernel

theorem classify_neg (p : Tag) (x : R8) (a b c : Z)
    (hp : ¬(evenZ a ∧ evenZ b ∧ evenZ c))
    (he : vals (-a) (-b) (-c) = prod (label p) (sqr x)) : answer p a b c := by
  obtain ⟨hg,hb,hn⟩ := signs_inv a b c
  rcases classify p x _ _ _ (hn hp) he with ⟨h,t⟩|r
  · exact .inl ⟨h,hg t⟩
  · exact .inr (hb r)
end X29.Ar
