import Conjectures.Goldbach.DswBreachCut.WiderRegion

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Refined
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (outer rightRate adjusted)
open DswBreach.Overlap (Extra admissible pairs paired adjusted_eq adjustedSum patchSum split_main patch_total overhead absorb_positive energy_bound lift_energy)


open Filter
open DswBreach.Overlap (threshold)
open DswBreach.Affine (cutoff lower_admissible region_shift total total_eq backwards shift_ne shift_left shifted shift_degree shift_size mult_le)
open Conjectures.Goldbach.DswProp26Bridge
open DswBreach.Zone (Region)
variable {u v w l E : ℕ}
theorem progression (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v z Y H c E : ℕ} {W T h : F[X]} {S : Finset (M F z)},
      admissible S (threshold n v E) h →
      Slot n u v z Y H c W.natDegree E →
      η*n ≤ E → T.natDegree+c = n-v →
      T.Monic → W.Monic → h ≠ 0 → IsCoprime h W → h.natDegree ≤ n →
      ∀ g : M F Y × M F c → ℂ, (∀ i ∈ outer Y c W h, ‖g i‖ ≤ 1) →
        ‖∑ i ∈ outer Y c W h, g i * Overlap.centered z H v S W h i.1.val (T*i.2.val)‖ ≤
          (Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(z+Y+c) := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let ψ := AddChar.traceChar F (Complex.isPrimitiveRoot_exp p hp.ne_zero)
  have hψ : ψ ≠ 1 := AddChar.traceChar_ne_one _
  filter_upwards [estimates ho hψ η hη,eventually_budget F hη] with n hest hb
  intro u v z Y H c E W T h S had hs he hT ht hw hh hc hd g hg
  obtain ⟨B,bud⟩ := hb
  obtain ⟨b,k,M,hb,hex,hje,hL⟩ := choose hs
  have hr := hb.sector he
  have hdeg : z+Y+W.natDegree = v+H := by have := hs.phase;have := hs.right;omega
  rw [← hT] at hr hL
  have ha := amplitude_estimate hr had hex hje hL bud hest.2 hψ ho hw hh hc hd ht g hg
  refine le_trans (le_of_eq (congrArg norm ?_)) ha
  refine sum_congr rfl fun i hi => congrArg (g i * ·) ?_
  exact Overlap.centered_eq had hψ hr.pos hw hc hdeg i.1 (mem_filter.mp (mem_product.mp hi).1).2 _



structure Residual (n u v z Y H d c w l E : ℕ) : Prop where
  region : Region n u v (2*E)
  short : w ≤ E
  low : l ≤ E
  order : z ≤ Y
  decomp : z+Y+u = n
  first : d+w = u
  second : c+v = n
  phase : l+c = d+H
  lower : 3*n ≤ 3*z+5*u+v+5000*E

lemma Residual.near (s : Residual n u v z Y H d c w l E)
    (he : 2*z+4*u+2*v ≤ 3*n+10000*E) :
    Slot n u (v-l) z Y H c w E ∧ l+c = n-(v-l) ∧ z+Y+w+d = n ∧
    Overlap.threshold n (v-l) E ≤ cutoff n v E := by
  obtain ⟨hr,hw,hl,hz,hy,hd,hc,hH,h₀⟩ := s
  have hg := hr.gap
  unfold Overlap.threshold cutoff
  exact ⟨⟨region_shift hr hl,hw,⟨by omega,by omega⟩,by omega,
    ⟨by omega,by omega,by omega⟩⟩,by omega,by omega,by omega⟩

lemma Residual.far (s : Residual n u v z Y H d c w l E)
    (he : 3*n+10000*E < 2*z+4*u+2*v) :
    Fourth.Long n u v z Y H d c w l E := by
  obtain ⟨hr,hw,hl,hz,hy,hd,hc,hH,_⟩ := s
  have ht := region_shift hr (Nat.zero_le E)
  rw [Nat.sub_zero] at ht
  exact ⟨ht,hw,hl,hz,hy,hd,hc,hH,by omega⟩

/- Uniform discrepancy with the orientation of the target sum.
   The two estimates overlap throughout a strip of width 5000 E. -/
theorem residual (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {κ η : ℝ} (hκ : 0 < κ) (hκ' : κ < 1/10) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v z Y H d c E : ℕ} {W T h : F[X]} {a : F} {S : Finset (M F z)},
      Residual n u v z Y H d c W.natDegree T.natDegree E →
      η*n ≤ E → T.Monic → W.Monic → a ≠ 0 → h ≠ 0 → h-C (1-a)*X^n ∈ dswV F n →
      IsCoprime h W → Overlap.admissible S (cutoff n v E) h →
      ∀ ds : Multiset ℕ, (∀ y ∈ ds, κ*n < (y:ℝ)) →
      ∀ f : F[X] → ℂ, (∀ P, ‖f P‖ ≤ 1) → (∀ P, f P ≠ 0 → IsCoprime P (h*W)) →
      ∀ g : M F c → ℂ, (∀ A, ‖g A‖ ≤ 1) →
        ‖total c Y d H S W T h ds f g‖ ≤
          (Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(Y+z+c) := by
  filter_upwards [progression F ho hη,Fourth.progression F ho hκ hκ' hη]
    with n hshort hlong
  intro u v z Y H d c E W T h a S hs he ht hw ha hh hsh hc had ds hds f hf hu g hg
  rcases le_or_gt (2*z+4*u+2*v) (3*n+10000*E) with hnear|hfar
  · obtain ⟨hs',hT,hD,hj⟩ := hs.near hnear
    have hv : T.natDegree+c+(v-T.natDegree)=n := by
      have := hs.second
      have := hs.low
      have := hs.region.gap
      omega
    rw [total_eq ha hsh ht hw hv hD H S ds f g hu,add_comm Y z]
    exact hshort (lower_admissible (shifted ha had) hj) hs' he hT ht hw (shift_ne ha hh)
      ((shift_left ha h).mpr hc) (shift_degree a (shift_size hsh)) _
      (fun i _ => mult_le hf hg W T h ds i)
  exact hlong (S := S) (W := W) (h := h) (hs.far hfar) he ht ds hds f hf
    (fun i => g i.1) (fun i _ => hg i.1)


end DswBreach.Refined
