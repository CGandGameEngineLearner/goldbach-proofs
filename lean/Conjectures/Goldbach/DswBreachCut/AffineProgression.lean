import Conjectures.Goldbach.DswBreachCut.AffineSum

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Affine
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}


structure Residual (n u v z Y H d c w l E : ℕ) : Prop where
  region : Region n u v (2*E)
  short : w ≤ E
  low : l ≤ E
  order : z ≤ Y
  decomp : z+Y+u = n
  first : d+w = u
  second : c+v = n
  phase : l+c = d+H
  lower : n ≤ z+2*u+5000*E

def cutoff (n v E : ℕ) := n-2*v-7000*E

lemma region_shift (hr : Region n u v (2*E)) (hl : l ≤ E) :
    Region n u (v-l) E := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  constructor <;> omega

lemma Residual.near (s : Residual n u v z Y H d c w l E)
    (he : 2*z+4*u+2*v ≤ 3*n+10000*E) :
    Slot n u (v-l) z Y H c w E ∧ l+c = n-(v-l) ∧ z+Y+w+d = n ∧
    Overlap.threshold n (v-l) E ≤ cutoff n v E := by
  obtain ⟨hr,hw,hl,hz,hy,hd,hc,hH,h₀⟩ := s
  have hg := hr.gap
  unfold Overlap.threshold cutoff
  exact ⟨⟨region_shift hr hl,hw,⟨by omega,by omega⟩,by omega,
    Or.inl ⟨by omega,h₀,by omega⟩⟩,by omega,by omega,by omega⟩

lemma Residual.far (s : Residual n u v z Y H d c w l E)
    (he : 3*n+10000*E < 2*z+4*u+2*v) :
    Fourth.Long n u v z Y H d c w l E := by
  obtain ⟨hr,hw,hl,hz,hy,hd,hc,hH,_⟩ := s
  have ht := region_shift hr (Nat.zero_le E)
  rw [Nat.sub_zero] at ht
  exact ⟨ht,hw,hl,hz,hy,hd,hc,hH,by omega⟩

omit [Fintype F] in
lemma lower_admissible {i j : ℕ} (had : Overlap.admissible S j h) (hij : i ≤ j) :
    Overlap.admissible S i h :=
  fun P hp => ⟨(had P hp).1,fun G hG he => hij.trans ((had _ hp).2 G hG he)⟩

lemma shift_size (hh : h-C (1-a)*X^n ∈ dswV F n) : h.natDegree ≤ n := by
  have hl := mem_degreeLT.mp (mem_dswV_iff.mp hh)
  have hu : (h-C (1-a)*X^n).natDegree ≤ n := by
    by_cases hn : h-C (1-a)*X^n = 0
    · rw [hn];simp
    rw [degree_eq_natDegree hn,Nat.cast_lt] at hl
    exact hl.le
  have ht := natDegree_add_le (h-C (1-a)*X^n) (C (1-a)*X^n)
  rw [sub_add_cancel] at ht
  exact ht.trans (max_le hu (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add])))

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
  filter_upwards [Overlap.progression F ho hη,Fourth.progression F ho hκ hκ' hη]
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

end DswBreach.Affine
