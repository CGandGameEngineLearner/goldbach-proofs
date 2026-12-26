import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup068

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnGrid
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
namespace Chart
open Ray
variable {C : Chart} {p q : Jet} {n : ℤ} {x A B t : ℝ}

def grid0 : Chart := ⟨⟨6133773,133773⟩,⟨6133773,133773⟩,⟨5732454,-267546⟩,⟨5732454,-267546⟩,⟨6133773,133773⟩,⟨11866227,-133773⟩,⟨8035591,44591⟩⟩

def logPoly0 : Jet := [13533269372944,13696282006518,170264688645,7469262668,225935607,9055642,340942,13850,562,23,1,0,0,0,0,0,0,0]

def costPoly0 : Jet := [502191395015,1002900915973,499424753346,-1086958610,198630806,943007,123281,2191,116,3,0,0,0,0,0,0,0,0,0,0]

def grid1 : Chart := ⟨⟨5310369,-957177⟩,⟨7224723,957177⟩,⟨3550554,-1914354⟩,⟨5464908,0⟩,⟨7224723,957177⟩,⟨10775277,-957177⟩,⟨8399241,319059⟩⟩

def logPoly1 : Jet := [68175972109324,49144992746022,12033165078748,5106964499113,2078641939698,908309709290,408792695066,189149695389,89257661982,42783017285,20761243330,10176355638,5029576538,2503202781,1253249843,630667757,318785129,161768981]

def costPoly1 : Jet := [23000570145497,32335451800076,10334618759168,1448901993302,572690304012,170410527594,64391082514,24569225321,9994807744,4190885345,1809766219,798772357,359089593,163894051,75771468,35418065,16714100,7953550,3812695,-216651]

def grid2 : Chart := ⟨⟨3944142,-409050⟩,⟨7772850,-409050⟩,⟨1636200,0⟩,⟨5464908,0⟩,⟨8590950,409050⟩,⟨9409050,-409050⟩,⟨8854650,136350⟩⟩

def logPoly2 : Jet := [123222320607046,-15633625389466,-676268263525,-42041610654,-3083992497,-248038301,-21093212,-1859578,-168037,-15457,-1441,-136,-13,-1,0,0,0,0]

def costPoly2 : Jet := [24485563199974,22816678525045,-1670317421362,-4725151402,-3370634074,-88508840,-10797104,-565371,-51385,-3676,-317,-26,-2,0,0,0,0,0,0,0]

def grid3 : Chart := ⟨⟨2585646,-949446⟩,⟨6414354,-949446⟩,⟨1636200,0⟩,⟨5464908,0⟩,⟨9949446,949446⟩,⟨8050554,-949446⟩,⟨8674518,-316482⟩⟩

def logPoly3 : Jet := [61786858365471,-51521767750606,-7837227003447,-1758475201797,-466512222325,-134937904506,-41031300182,-12881333849,-4134493441,-1348932922,-445719086,-148778572,-50077333,-16973661,-5787488,-1983478,-682810,-235978]

def costPoly3 : Jet := [36741740281624,27355293179354,-10598402319870,-1478293732514,-318136269946,-63835698070,-15004437050,-3754920616,-1007727286,-282593296,-82057668,-24451687,-7437804,-2300430,-721415,-228900,-73363,-23719,-7728,-628]

theorem match0 : Matched grid0 (1/3) (348197/1000000) := by
  refine ⟨by norm_num [finish,edge,left],by norm_num [finish,edge,left],
    by norm_num [finish,edge,left],by norm_num [grid0,finish,edge,left],?_⟩
  intro t ht
  have h₁ : left≤1-2*(within (1/3) (348197/1000000) t) := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  have h₂ : (within (1/3) (348197/1000000) t)≤1-(within (1/3) (348197/1000000) t)-edge := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  have h₃ : (within (1/3) (348197/1000000) t)≤1-(within (1/3) (348197/1000000) t) := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  simp only [start,stop,depth,balance,max_eq_right h₁,min_eq_left h₂,
    min_eq_left h₃]
  norm_num [within,grid0,Ray.ev,finish,edge,left]
  all_goals repeat' apply And.intro
  all_goals ring

theorem match1 : Matched grid1 (348197/1000000) (45455/100000) := by
  refine ⟨by norm_num [finish,edge,left],by norm_num [finish,edge,left],
    by norm_num [finish,edge,left],by norm_num [grid1,finish,edge,left],?_⟩
  intro t ht
  have h₁ : left≤1-2*(within (348197/1000000) (45455/100000) t) := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  have h₂ : 1-(within (348197/1000000) (45455/100000) t)-edge≤(within (348197/1000000) (45455/100000) t) := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  have h₃ : (within (348197/1000000) (45455/100000) t)≤1-(within (348197/1000000) (45455/100000) t) := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  simp only [start,stop,depth,balance,max_eq_right h₁,min_eq_right h₂,
    min_eq_left h₃]
  norm_num [within,grid1,Ray.ev,finish,edge,left]
  all_goals repeat' apply And.intro
  all_goals ring

theorem match2 : Matched grid2 (45455/100000) (1/2) := by
  refine ⟨by norm_num [finish,edge,left],by norm_num [finish,edge,left],
    by norm_num [finish,edge,left],by norm_num [grid2,finish,edge,left],?_⟩
  intro t ht
  have h₁ : 1-2*(within (45455/100000) (1/2) t)≤left := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  have h₂ : 1-(within (45455/100000) (1/2) t)-edge≤(within (45455/100000) (1/2) t) := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  have h₃ : (within (45455/100000) (1/2) t)≤1-(within (45455/100000) (1/2) t) := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  simp only [start,stop,depth,balance,max_eq_left h₁,min_eq_right h₂,
    min_eq_left h₃]
  norm_num [within,grid2,Ray.ev,finish,edge,left]
  all_goals repeat' apply And.intro
  all_goals ring

theorem match3 : Matched grid3 (1/2) finish := by
  refine ⟨by norm_num [finish,edge,left],by norm_num [finish,edge,left],
    by norm_num [finish,edge,left],by norm_num [grid3,finish,edge,left],?_⟩
  intro t ht
  have h₁ : 1-2*(within (1/2) finish t)≤left := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  have h₂ : 1-(within (1/2) finish t)-edge≤(within (1/2) finish t) := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  have h₃ : 1-(within (1/2) finish t)≤(within (1/2) finish t) := by
    norm_num [within,finish,edge,left]
    linarith only [ht.1,ht.2]
  simp only [start,stop,depth,balance,max_eq_left h₁,min_eq_right h₂,
    min_eq_right h₃]
  norm_num [within,grid3,Ray.ev,finish,edge,left]
  all_goals repeat' apply And.intro
  all_goals ring

end Chart
end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnData
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
namespace Chart
open Ray
variable {C : Chart} {p q : Jet} {n : ℤ} {x A B t : ℝ}

set_option maxRecDepth 4096 in
theorem cert0 : Cert grid0 (1/3) (348197/1000000) logPoly0 costPoly0 20037 :=
  ⟨match0,by unfold LogTest;decide +kernel,
    by unfold OuterTest;decide +kernel,by unfold DeltaTest;decide +kernel⟩

set_option maxRecDepth 4096 in
theorem begin0 : integrand (1/3)≤Jet.val logPoly0 0 := by
  rw [integrand_first,at_zero,show read (-1) logPoly0=0 by decide +kernel]
  simp

set_option maxRecDepth 4096 in
theorem cert1 : Cert grid1 (348197/1000000) (45455/100000) logPoly1 costPoly1 679691 :=
  ⟨match1,by unfold LogTest;decide +kernel,
    by unfold OuterTest;decide +kernel,by unfold DeltaTest;decide +kernel⟩

set_option maxRecDepth 4096 in
theorem next1 : Jet.val logPoly0 1≤Jet.val logPoly1 0 :=
  seam (by decide +kernel)

set_option maxRecDepth 4096 in
theorem cert2 : Cert grid2 (45455/100000) (1/2) logPoly2 costPoly2 456238 :=
  ⟨match2,by unfold LogTest;decide +kernel,
    by unfold OuterTest;decide +kernel,by unfold DeltaTest;decide +kernel⟩

set_option maxRecDepth 4096 in
theorem next2 : Jet.val logPoly1 1≤Jet.val logPoly2 0 :=
  seam (by decide +kernel)

set_option maxRecDepth 4096 in
theorem cert3 : Cert grid3 (1/2) finish logPoly3 costPoly3 516182 :=
  ⟨match3,by unfold LogTest;decide +kernel,
    by unfold OuterTest;decide +kernel,by unfold DeltaTest;decide +kernel⟩

set_option maxRecDepth 4096 in
theorem next3 : Jet.val logPoly2 1≤Jet.val logPoly3 0 :=
  seam (by decide +kernel)

end Chart
end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnFinish
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun
open ChenMoving.Tw.Local ChenMoving.Tw.Local.Pack
variable {ι : Type*} {s : Scale ι} {X Z H : ι → ℕ} {U : ι → Finset ℕ} 
    {f : ι → ℝ} {a b c : ℝ} {u : Bool}
variable (h : Setting s X H Z U)
namespace Setting
include h
open Turn

theorem tax_limit :
    Below s (tax s X H Z U (1/3) finish) (1672148/1000000) := by
  obtain ⟨h₀,g₀⟩ := Turn.part h Chart.cert0 Chart.begin0
  obtain ⟨h₁,g₁⟩ := Turn.part h Chart.cert1 (g₀.trans Chart.next1)
  obtain ⟨h₂,g₂⟩ := Turn.part h Chart.cert2 (g₁.trans Chart.next2)
  obtain ⟨h₃,_⟩ := Turn.part h Chart.cert3 (g₂.trans Chart.next3)
  have hl := h.tax_join le_rfl (by norm_num) h₀ h₁
  have hm := h.tax_join le_rfl (by norm_num) hl h₂
  exact (h.tax_join le_rfl (by norm_num) hm h₃).relax (by norm_num)

theorem tax_max :
    ∀ᶠ i in s.l, fee (X i) (H i) (endpoint s left i) (endpoint s edge i) (Z i) (U i)
      (1/3) finish < 168/100 * stake s Z H U false i := by
  filter_upwards [h.tax_limit (168/100) (by norm_num),(h.stake_rate false).pos]
    with i hi hp using (div_lt_iff₀ hp).mp hi

end Setting

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnTop
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
open Tw.Local StepWindowPhysicalSlice 
variable {X H k d y m z Y T : ℕ} {a b c : ℝ} {p : Triple}
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
 
open ChenSquareSample.BrunCut FareyBrun
variable {U : Finset ℕ} {E W : ℝ}
variable {u v r n : ℕ}

theorem Ready.top (h : Ready X k d) (hx : X≤2*m) (hm : m≤3*X) (he : u*v*r=m)
    (hu : v≤u) (hv : r≤u) (hk : k≤v) (hd : d≤r) :
    (X:ℝ)^(1/3:ℝ)/2≤u ∧ (u:ℝ)<4*(X:ℝ)^finish := by
  have hX : 0<(X:ℝ) := Nat.cast_pos.mpr h.big
  constructor
  · have hp : X≤(2*u)^3 := by
      have hh := Nat.mul_le_mul (Nat.mul_le_mul_left u hu) hv
      nlinarith [Nat.zero_le (u^3)]
    rw [div_le_iff₀' (by norm_num : (0:ℝ)<2)]
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
    rw [←rpow_mul_natCast hX.le]
    norm_num
    exact_mod_cast hp
  apply lt_of_mul_lt_mul_right _ (show 0≤(X:ℝ)^left*(X:ℝ)^edge by positivity)
  have hh : (u:ℝ)*(v*r:ℝ)≤3*(X:ℝ) := by
    rw [←mul_assoc]
    exact_mod_cast (he.le.trans hm)
  apply lt_of_le_of_lt ((mul_le_mul_of_nonneg_left
    (mul_le_mul (h.first.trans (Nat.cast_le.mpr hk))
      (h.next.trans (Nat.cast_le.mpr hd)) (by positivity) (Nat.cast_nonneg _))
      (Nat.cast_nonneg u)).trans hh)
  rw [mul_assoc,←rpow_add hX,←rpow_add hX,show finish+(left+edge)=1 by unfold finish;ring,
    rpow_one]
  linarith only [hX]

theorem Ready.place (h : Ready X k d) (hx : X≤2*m) (hm : m≤3*X) (he : u*v*r=m)
    (hu : v≤u) (hv : r≤u) (hk : k≤v) (hd : d≤r)
    (hu' : u∈m.primeFactors) (hv' : v∈m.primeFactors) (hr' : r∈m.primeFactors) :
    ![u,v,r]∈tuples X k d (1/3) finish m := by
  obtain ⟨h₁,h₂⟩ := h.top hx hm he hu hv hk hd
  have h₃ {l : ℕ} (hl : l∈m.primeFactors) : l.Prime ∧ l≤3*X := by
    obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hl
    exact ⟨hp,(Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd).trans hm⟩
  apply (tuples_mem h le_rfl).mpr
  refine ⟨?_,?_,?_,h₁,hk,hd,h₂⟩
  · simpa [Fin.prod_univ_three] using he
  · intro i
    fin_cases i
    · exact le_rfl
    · exact hu
    exact hv
  intro i
  fin_cases i
  · exact h₃ hu'
  · exact h₃ hv'
  exact h₃ hr'

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnTwo
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
open Tw.Local StepWindowPhysicalSlice 
variable {X H k d y m z Y T : ℕ} {a b c : ℝ} {p : Triple}
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
 
open ChenSquareSample.BrunCut FareyBrun
variable {U : Finset ℕ} {E W : ℝ}
variable {u v r n : ℕ}

theorem pair_sorted {S : Finset ℕ} (hs : S.card=2) :
    ∃ r u,r<u ∧ S={r,u} := by
  obtain ⟨r,u,he,hS⟩ := card_eq_two.mp hs
  rcases he.lt_or_gt with h|h
  · exact ⟨r,u,h,hS⟩
  exact ⟨u,r,h,by rw [hS,Finset.pair_comm]⟩

theorem Ready.cover (h : Ready X k d) (hx : X≤2*m) (hm : m≤3*X)
    (hs : Squarefree m) (hv : v∈m.primeFactors) (hk : k≤v)
    (hl : ∀ w∈m.primeFactors,v≤w) (hc : (m.primeFactors.erase v).card=2)
    (hd : ∀ w∈m.primeFactors.erase v,d≤w) :
    1≤tally X k d (1/3) finish m ∧ (d≤v → 2≤tally X k d (1/3) finish m) := by
  obtain ⟨r,u,hr,he⟩ := pair_sorted hc
  have hr' : r∈m.primeFactors.erase v := by simp [he]
  have hu' : u∈m.primeFactors.erase v := by simp [he]
  obtain ⟨hne,hr''⟩ := mem_erase.mp hr'
  have hu'' := (mem_erase.mp hu').2
  have hh := (mul_prod_erase _ (fun q => q) hv).trans (Nat.prod_primeFactors_of_squarefree hs)
  rw [he,prod_pair hr.ne] at hh
  have hp : u*v*r=m := by rw [←hh];ring
  have h₁ := h.place hx hm hp (hl _ hu'') hr.le hk (hd r hr') hu'' hv hr''
  constructor
  · unfold tally
    exact_mod_cast (show 1≤(tuples X k d (1/3) finish m).card from card_pos.mpr ⟨_,h₁⟩)
  intro hv₁
  have h₂ := h.place hx hm (show u*r*v=m by rw [←hp];ring)
    hr.le (hl _ hu'') (hk.trans (hl _ hr'')) hv₁ hu'' hr'' hv
  have hmem : ({![u,v,r],![u,r,v]}:Finset Triple)⊆tuples X k d (1/3) finish m :=
    insert_subset h₁ (singleton_subset_iff.mpr h₂)
  have hner : ![u,v,r]≠![u,r,v] := fun hh => hne (congrFun hh.symm 1)
  have hj := card_le_card hmem
  rw [card_pair hner] at hj
  unfold tally
  exact_mod_cast hj

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnThree
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
open Tw.Local StepWindowPhysicalSlice 
variable {X H k d y m z Y T : ℕ} {a b c : ℝ} {p : Triple}
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
 
open ChenSquareSample.BrunCut FareyBrun
variable {U : Finset ℕ} {E W : ℝ}
variable {u v r n : ℕ}

theorem three_cost {M : Finset ℕ} (hr : Ready X k d) (hs : Squarefree m)
    (hx : X≤2*m) (hX : m≤3*X) (hm : m<k*d^3) (hl : 2< m.primeFactorsList.length)
    (h : ∀ p∈m.primeFactors,k≤p ∧ (p<d → p∈M)) :
    1-1/2*(M.card:ℝ) ≤ tally X k d (1/3) finish m / 2 := by
  by_cases hc : 2≤M.card
  · have hh : (2:ℝ)≤M.card := by exact_mod_cast hc
    linarith only [hh,show 0≤tally X k d (1/3) finish m from tally_pos]
  have he : m.primeFactors.Nonempty :=
    card_pos.mp (by rw [show m.primeFactors.card = m.primeFactorsList.length from
      List.toFinset_card_of_nodup hs.nodup_primeFactorsList];omega)
  let p := m.primeFactors.min' he
  have hp : p∈m.primeFactors := min'_mem _ _
  have ha := (h p hp).1
  have hq (q) (hq : q∈m.primeFactors.erase p) : d≤q := by
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    by_contra! hlt
    have hsub : ({q,p}:Finset ℕ) ⊆ M := by
      intro i hi
      rcases mem_insert.mp hi with h₁|h₁
      · rw [h₁]; exact (h q hq).2 hlt
      rw [mem_singleton.mp h₁]
      exact (h p hp).2 ((min'_le _ q hq).trans_lt hlt)
    have ht := card_le_card hsub
    simp [hne] at ht
    omega
  have hb : 1≤d := le_trans (by decide : 1≤2) (hr.two.trans hr.small)
  obtain ⟨_,h₂⟩ := Tw.three_size hs hp ha hb hq hm hl
  obtain ⟨hu,hv⟩ := hr.cover hx hX hs hp ha (fun w hw => min'_le _ w hw) h₂ hq
  by_cases ht : p<d
  · have hh : (1:ℝ)≤M.card := by
      exact_mod_cast (card_pos.mpr (show M.Nonempty from ⟨p,(h p hp).2 ht⟩))
    linarith only [hh,hu]
  linarith only [Nat.cast_nonneg (α:=ℝ) M.card,hv (le_of_not_gt ht)]

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnPoint
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
open Tw.Local StepWindowPhysicalSlice 
variable {X H k d y m z Y T : ℕ} {a b c : ℝ} {p : Triple}
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
 
open ChenSquareSample.BrunCut FareyBrun
variable {U : Finset ℕ} {E W : ℝ}
variable {u v r n : ℕ}
open ChenSquareSample.RoughModel ArithmeticFunction

theorem support (h : 0< score z k d n) : safe z k (n+2) := by
  have hp := h.trans_le (basic ..).1
  by_contra hs
  simp [gate,ind,hs] at hp

theorem score_form (h : 0< score z k d n) :
    score z k d n=1-1/2*((((marks k d).filter (·∣n+2)).card):ℝ) := by
  simp only [score,gate,ind,one_dvd,support h,and_true,ite_true]
  rw [mul_comm (1/2:ℝ),←nsmul_eq_mul,←sum_const,sum_filter]
  simp only [mul_ite,mul_one,mul_zero]

theorem factors (h : 0< score z k d n) (hc : Clean z (n+2)) :
    ∀ p∈(n+2).primeFactors,k≤p ∧ (p<d → p∈(marks k d).filter (·∣n+2)) := by
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hpz : z<p := lt_of_not_ge fun H => hc p (Nat.mem_primesLE.mpr ⟨H,hpr⟩) hpd
  have ha : k≤p := le_of_not_gt fun hh => safe_iff.mp (support h) p hpr hpz hh hpd
  exact ⟨ha,fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨ha,h⟩,hpr⟩,hpd⟩⟩

theorem score_charge (hr : Ready X k d) (hB : 3*X<k*d^3) (hx : X≤2*(n+2)) (hn : n+2≤3*X)
    (hc : Clean z (n+2)) (ht : 0< score z k d n) (hs : Squarefree (n+2)) (hp : n.Prime) :
    max (score z k d n) 0 ≤ (if IsChen n then 1 else 0) + tally X k d (1/3) finish (n+2)/2 := by
  rw [max_eq_left ht.le]
  split
  · have hm := basic z k d n
    exact (hm.1.trans hm.2.2).trans (le_add_of_nonneg_right
      (div_nonneg tally_pos (by norm_num)))
  next hbad =>
    have hl : 2<(n+2).primeFactorsList.length := by
      by_contra! ht
      exact hbad ⟨hp,ht⟩
    rw [zero_add,score_form ht]
    exact three_cost hr hs hx hn (hn.trans_lt hB) hl (factors ht hc)

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnCount
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
open Tw.Local StepWindowPhysicalSlice 
variable {X H k d y m z Y T : ℕ} {a b c : ℝ} {p : Triple}
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
 
open ChenSquareSample.BrunCut FareyBrun
variable {U : Finset ℕ} {E W : ℝ}
variable {u v r n : ℕ}
open ChenSquareSample.RoughModel ArithmeticFunction

def selected (k d z T H : ℕ) :=
  (Sw.candidates z (AP.start T H) H T).filter fun n => 0< score z k d n

structure Stage (X H z k d : ℕ) : Prop where
  ready : Ready X k d
  size : AP.sizes X H
  cut : z≤H
  level : 2*Tw.height X≤X
  many : 3*X<k*d^3

namespace Stage
variable (h : Stage X H z k d)
include h

theorem spec (ht : T∈targets X) (hn : n∈selected k d z T H) :
    (AP.start T H<n ∧ n ≤ AP.start T H+H ∧ n+2≤3*X) ∧ 3<n ∧ z<n ∧ n≤T ∧ Tw.height X<n ∧
    T-n ∈ Ioc H (2*H) ∧ clean z (omitted T) n ∧ 0< score z k d n ∧ X≤2*(n+2) := by
  obtain ⟨hn,hp⟩ := mem_filter.mp hn
  obtain ⟨hn,hc⟩ := mem_filter.mp hn
  obtain ⟨hL,hU⟩ := mem_Ioc.mp hn
  obtain ⟨hX,hX'⟩ := target_inv ht
  have h₁ := h.size.1
  have h₂ := h.size.2.1
  have hw := h.cut
  have hd := h.level
  unfold AP.start at hL hU ⊢
  rw [mem_Ioc]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,hc,hp,by omega⟩

theorem scores (ht : T∈targets X) :
    (∑ n∈siftedPrimes (selected k d z T H),max (score z k d n) 0) ≤
      ((ChenMoving.candidates H T z).card:ℝ) +
        (∑ m∈Sw.eligible z T (Tw.height X) (AP.start T H+2) H,tally X k d (1/3) finish m)/2 := by
  let S := siftedPrimes (selected k d z T H)
  have mem (n) (hn : n∈S) : n∈selected k d z T H ∧ n.Prime ∧ Squarefree (n+2) := by
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2,hs⟩
  have spec (n) (hn : n∈S) := h.spec ht (mem n hn).1
  have hscore (n) (hn : n∈S) : max (score z k d n) 0 ≤ (if IsChen n then 1 else 0) +
      tally X k d (1/3) finish (n+2)/2 := by
    obtain ⟨h₁,_,hz,hh,_,_,hc,hf,hx⟩ := spec n hn
    obtain ⟨_,hp,hs⟩ := mem n hn
    exact score_charge h.ready h.many hx h₁.2.2 (clean_factors hp hz hh hc).2.1 hf hs hp
  apply (sum_le_sum hscore).trans
  rw [sum_add_distrib,←sum_div]
  apply add_le_add
  · rw [sum_boole]
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun n => T-n) ?_ ?_
    · intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨_,h₃,hz,hh,_,hI,hc,_⟩ := spec n hn
      obtain ⟨ha,hb,hd'⟩ := clean_factors (mem n hn).2.1 hz hh hc
      refine mem_filter.mpr ⟨mem_range.mpr (by simp only;omega),hI,hd',?_⟩
      rw [Nat.sub_sub_self hh]
      exact ⟨h₃,hp,ha,hb⟩
    · intro a ha b hb he
      have h₁ := (spec a (mem_filter.mp ha).1).2.2.2.1
      have h₂ := (spec b (mem_filter.mp hb).1).2.2.2.1
      simp only at he
      omega
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hi : Set.InjOn (fun n : ℕ => n+2) S := fun _ _ _ _ he => Nat.add_right_cancel he
  rw [←sum_image (f:=tally X k d (1/3) finish) hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => tally_pos)
  intro m hm
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
  obtain ⟨h₁,_,hz,hh,hD,_,hc,_⟩ := spec n hn
  have hp := (mem n hn).2.1
  obtain ⟨ha,hb,hc',hd'⟩ := clean_factors hp hz hh hc
  apply mem_filter.mpr
  rw [Nat.add_sub_cancel]
  exact ⟨mem_Ioc.mpr (by omega),Sw.shifted_clean hh ha hb hc' hd',hp,hD⟩
end Stage

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnCollect
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
open Tw.Local StepWindowPhysicalSlice 
variable {X H k d y m z Y T : ℕ} {a b c : ℝ} {p : Triple}
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
 
open ChenSquareSample.BrunCut FareyBrun
variable {U : Finset ℕ} {E W : ℝ}
variable {u v r n : ℕ}
open ChenSquareSample.RoughModel ArithmeticFunction

def waste (X H k : ℕ) : ℝ := 5*((H/(k-1)+(3*X).sqrt:ℕ):ℝ) * Real.log (3*X:ℕ)

def found (X H z : ℕ) (U : Finset ℕ) :=
  ∑ T∈U,((ChenMoving.candidates H T z).card:ℝ) * Real.log (3*X:ℕ)

namespace Stage
variable (h : Stage X H z k d)
include h

theorem collect (ht : T∈targets X) :
    (∑ n ∈ Sw.candidates z (AP.start T H) H T, vonMangoldt n * score z k d n) ≤
      ((ChenMoving.candidates H T z).card:ℝ) * Real.log (3*X:ℕ) +
        (∑ m∈Sw.eligible z T (Tw.height X) (AP.start T H+2) H,tally X k d (1/3) finish m)
          * Real.log (3*X:ℕ)/2 + waste X H k := by
  let S := selected k d z T H
  have hp : 0<k-1 := by have := h.ready.two;omega
  have hx := h.ready.big
  have hrough : ∀ n∈S,n.Prime → Rough (k-1) (n+2) := by
    intro n hn hn' p hpf
    obtain ⟨_,_,hz,hh,_,_,hc,hpass,_⟩ := h.spec ht hn
    have := (factors hpass (clean_factors hn' hz hh hc).2.1 p hpf).1
    omega
  apply le_trans (b:=∑ n∈S,vonMangoldt n * max (score z k d n) 0)
  · rw [show S=(Sw.candidates z (AP.start T H) H T).filter (fun n => 0< score z k d n) from rfl,
      sum_filter]
    apply sum_le_sum
    intro n _
    split
    · exact mul_le_mul_of_nonneg_left (le_max_left ..) vonMangoldt_nonneg
    next hn => exact mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg (le_of_not_gt hn)
  apply (Sw.strip_fee (by omega : 1≤3*X) hp S (y:=AP.start T H) (H:=H)
    (fun n hn => (h.spec ht hn).1) hrough (fun n => max (score z k d n) 0)
    (fun n => ⟨le_max_right ..,max_le ((basic z k d n).1.trans (basic z k d n).2.2) zero_le_one⟩)).trans
  apply (mul_le_mul_of_nonneg_right (add_le_add (h.scores ht) le_rfl)
    (Real.log_natCast_nonneg (3*X))).trans_eq
  unfold waste
  ring

theorem aggregate (hU : U⊆targets X) :
    gross U H z k d ≤ found X H z U + fee X H k d z U (1/3) finish + U.card*waste X H k := by
  apply (sum_le_sum fun T ht => h.collect (hU ht)).trans_eq
  simp only [found,fee,total,sum_add_distrib,←sum_div,←sum_mul,sum_const,nsmul_eq_mul]
end Stage

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnWaste
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Turn
open Jet
open Tw.Local StepWindowPhysicalSlice 
variable {X H k d y m z Y T : ℕ} {a b c : ℝ} {p : Triple}
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
 
open ChenSquareSample.BrunCut FareyBrun
variable {U : Finset ℕ} {E W : ℝ}
variable {u v r n : ℕ}

theorem card_bound (hx : 1≤X) (hU : U⊆targets X) : (U.card:ℝ)≤2*X := by
  have hh := card_le_card (show U⊆Icc X (2*X) from hU.trans (filter_subset ..))
  rw [Nat.card_Icc] at hh
  exact_mod_cast (show U.card≤2*X by omega)

theorem waste_le (hx : 1≤X) (hU : U⊆targets X) (hk : 2≤k) :
    U.card*waste X H k ≤
      (2*(X:ℝ))*(5*(2*(H:ℝ)/k+((3*X:ℕ):ℝ)^(1/2:ℝ))*log (3*X:ℕ)) := by
  have hc : ((H/(k-1):ℕ):ℝ)≤2*(H:ℝ)/k := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0<k))).mpr
    have hl : H/(k-1)*k≤2*H := by
      calc
        _ ≤ H/(k-1)*(2*(k-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*(H/(k-1)*(k-1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    exact_mod_cast hl
  have hs : ((3*X).sqrt:ℝ)≤((3*X:ℕ):ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le (3*X)
  have hl := Real.log_natCast_nonneg (3*X)
  apply le_trans (mul_le_mul_of_nonneg_right (card_bound hx hU) (show 0≤waste X H k by
    unfold waste;positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [waste,Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hc hs)
    (by norm_num)) hl

end Turn

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TurnProfit
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun
open ChenMoving.Tw.Local ChenMoving.Tw.Local.Pack
variable {ι : Type*} {s : Scale ι} {X Z H : ι → ℕ} {U : ι → Finset ℕ} 
    {f : ι → ℝ} {a b c : ℝ} {u : Bool}
variable (h : Setting s X H Z U)
namespace Setting
include h
open Turn

theorem stage :
    ∀ᶠ i in s.l,Stage (X i) (H i) (Z i) (endpoint s left i) (endpoint s edge i) := by
  have hk := size s left_pos.le
  have hd := size s (a:=edge) (by norm_num [edge,left])
  have h₁ := ((s.c 3).mul h.system.n).lt (hk.mul (hd.pow 3)) (by norm_num [left,edge])
  have h₂ := ((s.c 2).mul h.system.divisor).le h.system.n (by norm_num [d0])
  filter_upwards [h.turn_ready,h.system.range,
    h.system.presieve.le h.system.length (by norm_num),h₂,h₁] with i hr hs hc hd hm
  exact ⟨hr,hs.2,hc,hd,hm⟩

theorem waste_small :
    ∀ᶠ i in s.l,(U i).card*waste (X i) (H i) (endpoint s left i) <
      1/1000 * stake s Z H U false i := by
  have hk := size s left_pos.le
  have hx := ((s.c 3).mul h.system.n).rate.real (1/2)
  have hy := (h.system.length.rate.smul (by norm_num : (0:ℝ)<2)).div hk.rate
  have hw := ((hy.add hx).smul (by norm_num : (0:ℝ)<5)).mul h.log_three_rate
  have hh := (h.system.n.rate.smul (by norm_num : (0:ℝ)<2)).mul hw
  have hd := hh.lt ((h.stake_rate false).smul (by norm_num : (0:ℝ)<1/1000))
    (by norm_num [left,max_def])
  filter_upwards [h.turn_ready,h.sub,hd] with i hr hs he
  exact (waste_le hr.big hs hr.two).trans_lt he

theorem profit :
    ∀ᶠ i in s.l,1/200 * stake s Z H U false i < found (X i) (H i) (Z i) (U i) := by
  filter_upwards [h.direct_gain,h.tax_max,h.waste_small,h.stage,h.sub]
    with i hd ht hw hs hu
  linarith only [hd,ht,hw,hs.aggregate hu]

end Setting

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrizeValue
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun
open ChenMoving.Tw.Local Turn
variable {X H T q z i : ℕ} {a b c x y r L M E C D : ℝ} {U : Finset ℕ}

theorem supply_calc (hc : c≤expC/100) (hr : 0<r) (hL : 0<L)
    (hE : r*L≤E) (hM : 0≤M) (hM' : M≤2*L) (hy : 0≤y)
    (hx : x≤c*r^2/64*(3*y)) (hD : y*E≤D) :
    x*M ≤ 1/1000 * D * (expC*E/L) := by
  have hC := expC_pos
  have he := (mul_pos hr hL).trans_le hE
  have h₁ : x≤expC/100*r^2/64*(3*y) := hx.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (by norm_num)) (by positivity))
  apply (mul_le_mul h₁ hM' hM (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD
    (by norm_num : (0:ℝ)≤1/1000)) (show 0≤expC*E/L by positivity))
  rw [←mul_div_assoc,le_div_iff₀ hL]
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hr hL).le hE 2)
    (mul_nonneg hC.le hy)
  linarith only [h₂,show 0≤expC*y*E^2 by positivity]

theorem poor_target (hc : c≤expC/100) (hr : 0<rankAlpha q) (hx : 3≤X) (hz : 2≤z)
    (he : z=smallCut (3*H) q) (h₁ : rankAlpha q*log X≤log (z+1:ℕ))
    (ht : T % 6=4) (hf : ¬rich c q H T) :
    ((ChenMoving.candidates H T z).card:ℝ) * log (3*X:ℕ) ≤
      1/1000 * ((H:ℝ)*net false z (mass (omitted T))) * normal X z := by
  have hl : 0<log X := log_pos (Nat.one_lt_cast.mpr (by omega))
  have hm : log (3*X:ℕ)≤2*log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linarith only [log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hx : (3:ℝ)≤X)]
  apply supply_calc hc hr hl h₁ (log_natCast_nonneg _) hm (area_nonneg ht H z)
  · unfold rich at hf
    rw [he]
    apply (le_of_not_ge hf).trans_eq
    simp only [area,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [area,mul_assoc]
  have hh := AP.volume_lower ht z
  rw [Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (hh.trans (net_model hz (omitted_ok ht z)).1)
    (Nat.cast_nonneg _)


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrizeMass
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
open ChenSquareSample.BrunCut FareyBrun ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open ChenMoving.Tw.Local Turn
variable {X H T q z i : ℕ} {a b c x y r L M E C D : ℝ} {U : Finset ℕ}

theorem mass_upper (hx : 1≤X) (hU : U⊆targets X) (H z : ℕ) :
    baseTotal U H z ≤ (2*(X:ℝ))*H := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Turn.card_bound hx hU) (Nat.cast_nonneg H))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro T ht
  apply mul_le_of_le_one_right (Nat.cast_nonneg H)
  have hv := omitted_ok (mem_filter.mp (hU ht)).2 z
  unfold AP.volume
  apply le_trans _ (show (∏ _p∈FareyBrun.primes z,(1:ℝ))≤1 by simp)
  apply Finset.prod_le_prod₀
  · intro p hp
    have h := (hv.2 p (mem_filter.mp hp).2 (mem_Icc.mp (mem_filter.mp hp).1).2).2
    linarith only [h]
  intro p _
  exact sub_le_self _ (by unfold AP.mass;positivity)

theorem mass_lower (hz : 2≤z) (hU : U⊆targets X) (hb : 0≤b)
    (hd : ∀ T∈U, b≤density (forbidden T) z) (hc : a≤U.card) :
    a*((H:ℝ)*b) ≤ baseTotal U H z := by
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0≤(H:ℝ)*b)).trans
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro T ht
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg H)
  have hl : 1≤log ((z:ℝ)+1) := by
    have hm : (2:ℝ)≤z := by exact_mod_cast hz
    linarith only [log_three_gt_d9,log_le_log (by norm_num : (0:ℝ)<3)
      (show 3≤(z:ℝ)+1 by linarith)]
  exact (hd T ht).trans ((le_mul_of_one_le_right (hb.trans (hd T ht)) hl).trans
    (volume_lower (mem_filter.mp (hU ht)).2 z))

theorem found_upper (hc : c≤expC/100) (hr : 0<rankAlpha q) (hx : 3≤X) (hz : 2≤z)
    (he : z=smallCut (3*H) q) (h₁ : rankAlpha q*log X≤log (z+1:ℕ))
    (hU : U⊆targets X) (hf : ∀ T∈U,¬rich c q H T) :
    found X H z U ≤ 1/1000 * (budget false U H z * normal X z) := by
  exact (sum_le_sum fun T ht =>
    poor_target hc hr hx hz he h₁ (mem_filter.mp (hU ht)).2 (hf T ht)).trans_eq (by
      rw [budget,←sum_mul,←mul_sum,mul_assoc])


end ChenMoving.Bound
end
end
