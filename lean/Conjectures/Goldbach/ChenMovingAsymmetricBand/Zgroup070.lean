import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup069

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrizeFailure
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

def shortage (c : ℝ) (q X H : ℕ) :=
  (Icc X (2*X)).filter (fun n => n % 6=4 ∧ ¬rich c q H n)

structure Deficit (i X H z : ℕ) (U : Finset ℕ) : Prop where
  big : i+1≤X
  growing : i+2≤z
  size : AP.sizes X H
  slow : (z:ℝ)≤(X:ℝ)^Tw.Local.loss i
  subset : U⊆targets X
  major : (X:ℝ)^(1-Tw.Local.loss i)*((H:ℝ)*(X:ℝ)^(-Tw.Local.loss i))≤baseTotal U H z
  poor : found X H z U ≤ 1/1000 * (budget false U H z * normal X z)

theorem frequent (hn : ¬ ChenMoving.claim) (i : ℕ) :
    ∃ c : ℝ,∃ q : ℕ, c≤expC/100 ∧ suitable q ∧ 2*rankAlpha q≤Tw.Local.loss i ∧
      ∃ᶠ X : ℕ in atTop, (X:ℝ)^(1-Tw.Local.loss i) < (shortage c q X (ChenMoving.scale X)).card := by
  obtain ⟨c₁,h₁,hc⟩ := small_side
  let c := min c₁ (expC/100)
  have hc' : 0<c := lt_min h₁ (div_pos expC_pos (by norm_num))
  obtain ⟨q,hq,hb,hq'⟩ := (eventually_suitable.and ((hc c hc' (min_le_left ..)).and
    (eventually_ge_atTop (2*(i+1))))).exists
  have hu : 2*rankAlpha q ≤ Tw.Local.loss i := by
    have h₁ : 2*((i:ℝ)+1)≤q := by exact_mod_cast hq'
    have h₂ : 1≤(q:ℝ) := Nat.one_le_cast.mpr (by omega)
    have h₃ := pow_le_pow_right₀ h₂ (by decide : 1≤3)
    rw [pow_one] at h₃
    unfold rankAlpha Tw.Local.loss
    field_simp
    linarith
  refine ⟨c,q,min_le_right ..,hq,hu,?_⟩
  by_contra h
  push Not at h
  apply hn
  apply of_supply hb
  refine ⟨Tw.Local.loss i,1,loss_pos i,zero_lt_one,?_⟩
  filter_upwards [h,eventually_ge_atTop (32768:ℕ)] with X hx hl
  exact ⟨_,scale_allowed hl,by rw [one_mul];exact hx⟩

theorem deficit (hn : ¬ ChenMoving.claim) (i : ℕ) :
    ∃ X H z : ℕ,∃ U : Finset ℕ,Deficit i X H z U := by
  obtain ⟨c,q,hc,hq,hu,hf⟩ := frequent hn i
  obtain ⟨X,h₀,hx,hz,hs,hr,hl,hd⟩ := (hf.and_eventually ((eventually_ge_atTop (i+3)).and
    (((cut_top hq).eventually_ge_atTop (i+2)).and (scale_sizes.and (scale_region.and
    (Tw.levels.and (rel_floor (loss_pos i) zero_lt_one))))))).exists
  let H := ChenMoving.scale X
  let z := smallCut (3*H) q
  let U := shortage c q X H
  change i+2≤z at hz
  have hv : 2≤z := by omega
  have hp : 1≤X := by omega
  have ht : U⊆targets X :=
    fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩
  have hw := cut_bounds hq hr hl.1 hv
  have hw' : z≤X := hw.size.trans (by have := hr.2.1;omega)
  refine ⟨X,H,z,U,by omega,hz,hs,?_,ht,?_,?_⟩
  · have he : ((3*H:ℕ):ℝ)≤X := Nat.cast_le.mpr (by have := hr.2.1;unfold H;omega)
    refine (Nat.floor_le (by positivity : 0≤((3*H:ℕ):ℝ)^(2*rankAlpha q))).trans ?_
    exact (rpow_le_rpow (Nat.cast_nonneg _) he (by have := hq.1;positivity)).trans
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) hu)
  · refine mass_lower hv ht (by positivity) ?_ h₀.le
    intro T hT
    simpa only [one_mul] using hd T z (mem_filter.mp (ht hT)).2 hw'
  exact found_upper hc hq.1 (by omega) hv rfl hw.ratio ht
    (fun _ hT => (mem_filter.mp hT).2.2)


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrizeGoal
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

theorem conclusion : ChenMoving.claim := by
  by_contra hn
  choose X H Z U ht using deficit hn
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u:Filter ℕ)≤atTop := Ultrafilter.of_le _
  have hg : Tendsto X (↑u) atTop := (tendsto_atTop_mono
    (fun i => (Nat.le_succ _).trans (ht i).big) tendsto_id).mono_left hu
  have hz : Tendsto Z (↑u) atTop := (tendsto_atTop_mono
    (fun i => (by omega : i≤ i+2).trans (ht i).growing) tendsto_id).mono_left hu
  let s : Scale ℕ := ⟨↑u,fun i => X i,tendsto_natCast_atTop_atTop.comp hg⟩
  have hx : Count s X 1 := s.rate
  have hl : Tendsto Tw.Local.loss s.l (𝓝 0) := loss_tendsto.mono_left hu
  have hs := Eventually.of_forall (f:=s.l) (fun i => (ht i).size)
  have hh := small_length hx hs
  have hZ : Count s Z 0 := by
    apply (s.c 1).rate.squeeze (Van.variablePow (s:=s) hl) _ (Eventually.of_forall fun i => (ht i).slow)
    exact Eventually.of_forall fun i => Nat.cast_le.mpr (show 1≤Z i by have := (ht i).growing;omega)
  have sys : ScaleData s X H Z (fun i => Tw.height (X i)) :=
    ⟨fun _ => rfl,Eventually.of_forall (fun i => ⟨by have := (ht i).growing;omega,(ht i).size⟩),
      hh,hZ,fun _ => rfl⟩
  have hm : Rate s (fun i => baseTotal (U i) (H i) (Z i)) (5/3) := by
    have h₁ : Rate s (fun i => s.X i^(1-Tw.Local.loss i)) 1 :=
      Van.variablePow (by simpa using hl.const_sub (1:ℝ))
    have h₂ : Rate s (fun i => s.X i^(-Tw.Local.loss i)) 0 :=
      Van.variablePow (by simpa using hl.neg)
    refine (h₁.mul (hh.rate.mul h₂)).adjust (by norm_num : (1:ℝ)+(2/3+0)=5/3) |>.squeeze
      (((hx.rate.smul (by norm_num : (0:ℝ)<2)).mul hh.rate).adjust (by norm_num)) ?_ ?_
    · exact Eventually.of_forall fun i => (ht i).major
    exact Eventually.of_forall fun i => mass_upper (by have := (ht i).big;omega :
      1≤X i) (ht i).subset _ _
  have h : Setting s X H Z U := ⟨sys,⟨u,rfl⟩,hz,Eventually.of_forall fun i => (ht i).subset,hm⟩
  have : s.l.NeBot := h.ultra.ne
  obtain ⟨i,hi,hp⟩ := (h.profit.and (h.stake_rate false).pos).exists
  have he : found (X i) (H i) (Z i) (U i) ≤ 1/1000 * stake s Z H U false i := (ht i).poor
  linarith only [hi,hp,he]


end ChenMoving.Bound
end
end
