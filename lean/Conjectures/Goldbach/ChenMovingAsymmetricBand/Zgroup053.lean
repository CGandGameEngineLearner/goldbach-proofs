import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup052

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.JetDirect
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Jet
/- The integer bounds below are checked by kernel reduction. -/

def two : Jet := [200000000000000]

def lof2 : Jet := [81093021611582,66666666657041,-11111111111111,2469135802469,-617283950617,164609053498,-45724737083,13064210595,-3810394757,1129005854,-338701756,102636896,-31361274,9649623,-2986788,929223,-290382,91100,-28680,9057,-2868,910]

def loF2 : Jet := [200000000000000]

def lof3 : Jet := [183258146355315,39999999999940,-4000000000000,533333333333,-80000000000,12800000000,-2133333333,365714286,-64000000,11377778,-2048000,372364,-68267,12603,-2341,437,-82,15,-3,1,0,0]

def loF3 : Jet := [209322058739486,16218604321617,5044806233472,-1413381571870,335464025904,-78365602169,18547902145,-4486061427,1111666015,-282304953,73395009,-19502761,5286121,-1458380,408694,-116113,33386,-9701,2845,-841,250,-75]

def lof4 : Jet := [251047339070883,29903151248401,-977467637634,333321024226,-86190880162,19435072759,-4179546809,890309857,-191396972,41949870,-9426483,2177401,-517312,126306,-31636,8110,-2123,566,-153,42,-12,3]

def loF4 : Jet := [254293257731061,26179735193564,987161771880,-284491597322,49528861618,-7946155613,1250732811,-196688371,31116659,-4967195,801179,-130647,21541,-3591,605,-103,18,-3,1,0,0,0]

def hif2 : Jet := [81093021630833,66666666676292,-11111111111111,2469135802469,-617283950617,164609053498,-45724737083,13064210595,-3810394757,1129005854,-338701756,102636896,-31361274,9649623,-2986788,929223,-290382,91100,-28680,9057,-2868,910]

def hiF2 : Jet := [200000000000000]

def hif3 : Jet := [183258146393937,40000000000060,-4000000000000,533333333333,-80000000000,12800000000,-2133333333,365714286,-64000000,11377778,-2048000,372364,-68267,12603,-2341,437,-82,15,-3,1,0,0]

def hiF3 : Jet := [209322058742955,16218604326869,5044806235012,-1413381572076,335464025935,-78365602174,18547902146,-4486061427,1111666015,-282304953,73395009,-19502761,5286121,-1458380,408694,-116113,33386,-9701,2845,-841,250,-75]

def hif4 : Jet := [251047339110026,29903151249086,-977467637295,333321024267,-86190880174,19435072761,-4179546809,890309857,-191396972,41949870,-9426483,2177401,-517312,126306,-31636,8110,-2123,566,-153,42,-12,3]

def hiF4 : Jet := [254293257747189,26179735199184,987161771495,-284491597285,49528861614,-7946155613,1250732811,-196688371,31116659,-4967195,801179,-130647,21541,-3591,605,-103,18,-3,1,0,0,0]

set_option maxRecDepth 4096 in
theorem last_lo : 0≤floorVal (sub loF3 (lin 7 1 (der lof4))) := by decide +kernel
end Jet

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.JetStep
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Jet
open Set
variable {f g u v : ℝ → ℝ} {A B : ℝ} {p q r s : Jet} {n : ℤ}

theorem compare (hA : f A≤g A)
    (hf : ∀ x ∈ Set.Icc A B,HasDerivAt f (u x) x)
    (hg : ∀ x ∈ Set.Icc A B,HasDerivAt g (v x) x)
    (he : ∀ x ∈ Set.Icc A B,u x≤v x) :
    ∀ x ∈ Set.Icc A B,f x≤g x := by
  have hd (x) (hx : x∈Set.Icc A B) : HasDerivAt (g-f) (v x-u x) x :=
    (hg x hx).sub (hf x hx)
  have hm : MonotoneOn (g-f) (Set.Icc A B) := monotoneOn_of_hasDerivWithinAt_nonneg
    (f':=v-u) (convex_Icc ..) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => sub_nonneg.mpr (he x (interior_subset hx)))
  intro x hx
  exact sub_nonneg.mp ((sub_nonneg.mpr hA).trans
    (hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1))

def Traps (p q : Jet) (f : ℝ → ℝ) := ∀ x∈Set.Icc (0:ℝ) 1,val p x≤f x ∧ f x≤val q x

theorem step (h : Traps r s f) (hn : 1<n)
    (hl : 0≤floorVal (sub r (lin n 1 (der p))))
    (hu : 0≤floorVal (sub (lin n 1 (der q)) s))
    (ha : val p 0 ≤ g 0) (hb : g 0 ≤ val q 0)
    (hg : ∀ x∈Set.Icc (0:ℝ) 1,HasDerivAt g (f x / fac n x) x) :
    Traps p q g := by
  have hp (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) : 0<fac n x := by
    have : (1:ℝ)<n := by exact_mod_cast hn
    unfold fac
    linarith [hx.1]
  have h₁ := compare (u:=grad p) (v:=fun x => f x / fac n x) ha
    (fun x _ => deriv_val p x) hg fun x hx =>
      (le_div_iff₀ (hp x hx)).mpr ((below hl hx).trans (h x hx).1)
  have h₂ := compare (v:=grad q) (u:=fun x => f x / fac n x) hb hg
    (fun x _ => deriv_val q x) fun x hx =>
      (div_le_iff₀ (hp x hx)).mpr ((h x hx).2.trans (above hu hx))
  exact fun x hx => ⟨h₁ x hx,h₂ x hx⟩

theorem ends (h : Traps p q f) (hl : read (-1) r≤read 1 p) (hu : read 1 q≤read (-1) s) :
    val r 0 ≤ f 1 ∧ f 1≤val s 0 :=
  ⟨(back hl).trans (h 1 (by simp)).1,(h 1 (by simp)).2.trans (seam hu)⟩

theorem two_val (x : ℝ) : val two x=2 := by
  norm_num [val,two,raw,scale]

theorem const_two : Traps two two (fun _ => 2) := by
  intro x hx
  rw [two_val]
  exact ⟨le_rfl,le_rfl⟩
end Jet

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.JetFun
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Jet
def part (x : ℝ) := ∫ t in (2:ℝ)..x, log (t-1)/t
def inc (x : ℝ) := (x-1)⁻¹ * (1+part (x-2))

def small (x : ℝ) := 2 * log (x-1)
def big (x : ℝ) := 2 * (1+part (x-1))
def more (x : ℝ) := 2 * (log 3 + ∫ t in (4:ℝ)..x,inc t)

theorem pFTC {f : ℝ → ℝ} {x a b : ℝ}
    (h : ∀ y : ℝ,a<y → ContinuousAt f y) (hb : a<b) (hx : a<x) :
    HasDerivAt (fun z => ∫ t in b..z,f t) (f x) x := by
  have hc : ContinuousOn f (Set.uIcc b x) :=
    fun y hy => (h _ ((lt_min hb hx).trans_le hy.1)).continuousWithinAt
  have hh : ContinuousOn f (Set.Ioi a) := fun _ hy => (h _ hy).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    hc.intervalIntegrable
    (hh.stronglyMeasurableAtFilter isOpen_Ioi _ hx) (h _ hx)

theorem part_d {x : ℝ} (hx : 1<x) : HasDerivAt part (log (x-1)/x) x := by
  apply pFTC (a:=1) _ (by norm_num) hx
  intro y hy
  exact ((continuousAt_id.sub (continuousAt_const (y:=(1:ℝ)))).log
    (show y-1≠0 by linarith)).div continuousAt_id (show y≠0 by linarith)

theorem inc_c {x : ℝ} (hx : 3<x) : ContinuousAt inc x := by
  have hc := (part_d (show 1<x-2 by linarith)).continuousAt
  unfold inc
  have ht : ContinuousAt (fun t : ℝ => part (t-2)) x :=
    hc.comp (f:=fun t : ℝ => t-2) (continuousAt_id.sub continuousAt_const)
  exact ((continuousAt_id.sub (continuousAt_const (y:=(1:ℝ)))).inv₀
    (show x-1≠0 by linarith)).mul (continuousAt_const.add ht)

theorem small_d {x : ℝ} (hx : 2≤x) : HasDerivAt small (2/(x-1)) x := by
  have hd := (((hasDerivAt_id' x).sub_const 1).log (by linarith)).const_mul 2
  rw [mul_one_div] at hd
  exact hd

theorem big_d {x : ℝ} (hx : 3≤x) : HasDerivAt big (small (x-1)/(x-1)) x := by
  have hd := (((part_d (show 1<x-1 by linarith)).comp x
    ((hasDerivAt_id' x).sub_const 1)).const_add 1).const_mul 2
  rw [mul_one,← mul_div_assoc] at hd
  exact hd

theorem more_d {x : ℝ} (hx : 4≤x) : HasDerivAt more (big (x-1)/(x-1)) x := by
  have hd := ((pFTC (f:=inc) (b:=4) (fun t ht => inc_c ht) (by norm_num) (show 3<x by linarith)).const_add
    (log 3)).const_mul 2
  rw [show big (x-1)/(x-1)=2*inc x by unfold big inc;rw [show x-1-1=x-2 by ring]; ring]
  exact hd
end Jet

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.JetTrap
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Jet
theorem zero_p (p : Jet) (h : read (-1) p=0) : val p 0=0 := by rw [at_zero,h];simp

theorem init_p (p : Jet) (h : read (-1) p=2*scale) : val p 0=2 := by
  rw [at_zero,h,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ positive.ne']


set_option maxRecDepth 4096 in
theorem boxf2 : Traps lof2 hif2 (fun x => small (2+x)) := by
  have hh : small (2+0)=0 := by norm_num [small]
  refine step (n:=3) const_two (by decide) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · exact le_of_eq ((zero_p _ (by decide +kernel)).trans hh.symm)
  · exact le_of_eq (hh.trans (zero_p _ (by decide +kernel)).symm)
  intro x hx
  have h := (small_d (show 2≤2+x by linarith [hx.1])).comp x ((hasDerivAt_id' x).const_add 2)
  rw [mul_one,show (2:ℝ)+x-1=fac 3 x by norm_num [fac];ring] at h
  exact h

set_option maxRecDepth 4096 in
theorem boxf3 : Traps lof3 hif3 (fun x => small (3+x)) := by
  have he := ends (r:=lof3) (s:=hif3) boxf2 (by decide +kernel) (by decide +kernel)
  have hh : small (3+0)=small (2+1) := by norm_num
  refine step (n:=5) const_two (by decide) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · exact he.1.trans hh.ge
  · exact hh.le.trans he.2
  intro x hx
  have h := (small_d (show 2≤3+x by linarith [hx.1])).comp x ((hasDerivAt_id' x).const_add 3)
  rw [mul_one,show (3:ℝ)+x-1=fac 5 x by norm_num [fac];ring] at h
  exact h

set_option maxRecDepth 4096 in
theorem boxF3 : Traps loF3 hiF3 (fun x => big (3+x)) := by
  have hh : big (3+0)=2 := by norm_num [big,part]
  refine step (n:=5) boxf2 (by decide) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · exact le_of_eq ((init_p _ (by decide +kernel)).trans hh.symm)
  · exact le_of_eq (hh.trans (init_p _ (by decide +kernel)).symm)
  intro x hx
  have h := (big_d (show 3≤3+x by linarith [hx.1])).comp x ((hasDerivAt_id' x).const_add 3)
  rw [mul_one,show (3:ℝ)+x-1=fac 5 x by norm_num [fac];ring] at h
  rw [show fac 5 x=2+x by norm_num [fac]] at h ⊢
  exact h

set_option maxRecDepth 4096 in
theorem boxf4 : Traps lof4 hif4 (fun x => more (4+x)) := by
  have he := ends (r:=lof4) (s:=hif4) boxf3 (by decide +kernel) (by decide +kernel)
  have hh : more (4+0)=small (3+1) := by norm_num [more,small]
  refine step (n:=7) boxF3 (by decide) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · exact he.1.trans hh.ge
  · exact hh.le.trans he.2
  intro x hx
  have h := (more_d (show 4≤4+x by linarith [hx.1])).comp x ((hasDerivAt_id' x).const_add 4)
  rw [mul_one,show (4:ℝ)+x-1=fac 7 x by norm_num [fac];ring] at h
  rw [show fac 7 x=3+x by norm_num [fac]] at h ⊢
  exact h

set_option maxRecDepth 4096 in
theorem boxF4 : Traps loF4 hiF4 (fun x => big (4+x)) := by
  have he := ends (r:=loF4) (s:=hiF4) boxF3 (by decide +kernel) (by decide +kernel)
  have hh : big (4+0)=big (3+1) := by norm_num
  refine step (n:=7) boxf3 (by decide) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · exact he.1.trans hh.ge
  · exact hh.le.trans he.2
  intro x hx
  have h := (big_d (show 3≤4+x by linarith [hx.1])).comp x ((hasDerivAt_id' x).const_add 4)
  rw [mul_one,show (4:ℝ)+x-1=fac 7 x by norm_num [fac];ring] at h
  rw [show fac 7 x=3+x by norm_num [fac]] at h ⊢
  exact h


end Jet

end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.JetSieve
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
namespace Jet
def top : ℝ := 3093403/1000000
def bottom : ℝ := 3082597/1000000
def mid : ℝ := 9999/20000
def left : ℝ := 909/10000
def right : ℝ := 607/2000

theorem meets : 11/2*big 5/5<top ∧ bottom<11/2*more 5/5 := by
  have a := (boxF4 1 (by simp)).2
  have b := (boxf4 1 (by simp)).1
  rw [at_one] at a b
  have h : read 1 hiF4 ≤281218340000000 := by decide +kernel
  have k : 280236140000000 ≤ read 1 lof4 := by decide +kernel
  have hl : (read 1 hiF4:ℝ)≤281218340000000 := by exact_mod_cast h
  have hk : (280236140000000:ℝ)≤read 1 lof4 := by exact_mod_cast k
  norm_num [top,bottom,scale] at a b ⊢
  constructor <;> linarith only [hl,hk,a,b]

theorem less {p q : Jet} (h : 0<floorVal (sub q p)) {x : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) : val p x<val q x := by
  have hl := (show (0:ℝ)<floorVal (sub q p) by exact_mod_cast h).trans_le
    (raw_floor _ (abs_le.mpr (show -(1:ℝ)≤2*x-1 ∧ 2*x-1≤1 from
      ⟨by linarith [hx.1],by linarith [hx.2]⟩)))
  rw [raw_sub,sub_pos] at hl
  exact div_lt_div_of_pos_right hl positive

def Under (j : ℤ) (p q : Jet) :=
  ∀ x∈Set.Icc (0:ℝ) 1,grad p x * fac j x < val q x
def Over (j : ℤ) (p q : Jet) :=
  ∀ x∈Set.Icc (0:ℝ) 1,val q x < grad p x * fac j x

theorem under {j : ℤ} {p q : Jet} (h : 0<floorVal (sub q (lin j 1 (der p)))) :
    Under j p q := fun _ hx => (identity _ _ _).ge.trans_lt (less h hx)

theorem higher {j : ℤ} {p q : Jet} (h : 0<floorVal (sub (lin j 1 (der p)) q)) :
    Over j p q := fun _ hx => (less h hx).trans_le (identity _ _ _).le

theorem link {p q : Jet} (h : read 1 p < read (-1) q) : val p 1<val q 0 := by
  rw [at_one,at_zero]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) positive

theorem reverse {p q : Jet} (h : read (-1) q < read 1 p) : val q 0<val p 1 := by
  rw [at_one,at_zero]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) positive

theorem good_low {p : Jet} (h : read 1 p < 308259700000000) : val p 1<bottom := by
  rw [at_one]
  have : (read 1 p:ℝ)<308259700000000 := by exact_mod_cast h
  norm_num [scale,bottom]
  linarith

theorem good_high {p : Jet} (h : 309340300000000 < read 1 p) : top<val p 1 := by
  rw [at_one]
  have : (309340300000000:ℝ)<read 1 p := by exact_mod_cast h
  norm_num [scale,top]
  linarith

def l15 : Jet := [279070897407347,29903151263372,-977467638315,333321024364,-86190880185,19435072762,-4179546809,890309857,-191396972,41949870,-9426483,2177401,-517312,126306,-31636,8110,-2123,566,-153,42,-12,3]
def l14 : Jet := [211281704557612,40000000020059,-4000000002000,533333333600,-80000000040,12800000006,-2133333334,365714286,-64000000,11377778,-2048000,372364,-68267,12603,-2341,437,-82,15,-3,1,0,0]
def l13 : Jet := [109116579643413,66666666709639,-11111111116667,2469135803704,-617283950926,164609053580,-45724737106,13064210602,-3810394759,1129005855,-338701756,102636896,-31361274,9649623,-2986788,929223,-290382,91100,-28680,9057,-2868,910]
def u15 : Jet := [282415231156325,26179735179276,987161772901,-284491597419,49528861628,-7946155615,1250732811,-196688371,31116659,-4967195,801179,-130647,21541,-3591,605,-103,18,-3,1,0,0,0]
def u14 : Jet := [237444032298400,16218604301618,5044806235472,-1413381572137,335464025944,-78365602176,18547902146,-4486061427,1111666015,-282304953,73395009,-19502761,5286121,-1458380,408694,-116113,33386,-9701,2845,-841,250,-75]
def u1c : Jet := [228121973681228]
def l25 : Jet := [279197946794478,29680504049888,-841368734261,280314321000,-70447641723,15431364821,-3240050548,678360811,-144290424,31472075,-7069420,1637377,-390770,95917,-24154,6224,-1637,438,-119,33,-9,3]
def l24 : Jet := [213140619840867,38020328963585,-3168360746962,352040082996,-44005010374,5867334717,-814907600,116415371,-16977242,2515147,-377272,57162,-8733,1344,-208,32,-5,1,0,0,0,0]
def l23 : Jet := [120645118979651,57030493445421,-7128811680663,1188135280110,-222775365021,44555073004,-9282306876,1989065759,-435108135,96690697,-21755407,4944411,-1133094,261483,-60701,14164,-3320,781,-184,44,-10,2]
def u25 : Jet := [282284372039127,26410213057158,849361685179,-237446807182,38927304848,-5892730486,880492759,-132433748,20199227,-3133247,494713,-79490,12987,-2155,363,-62,11,-2,0,0,0,0]
def u24 : Jet := [235653199044698,18186096590089,4040047509922,-1066178118695,236152923325,-52063188141,11803472063,-2774894512,676843171,-170835928,44442153,-11865504,3238298,-900267,254204,-72729,21043,-6148,1811,-538,161,-48]
def u2c : Jet := [222877031143270]
def u35 : Jet := [282152472996866,26642577467567,711109468499,-191274153498,28933204484,-3993445708,538220068,-72218357,9717873,-1315559,179440,-24678,3423,-479,68,-10,1,0,0,0,0,0]
def u34 : Jet := [233879775970689,20107519813203,3076914469346,-737924478853,141746196528,-26325338371,4893937913,-920141294,175626142,-34076246,6722949,-1348256,274656,-56782,11901,-2526,542,-118,26,-6,1,0]
def u3c : Jet := [217761198939942]
end Jet

end ChenMoving.Bound
end
end
