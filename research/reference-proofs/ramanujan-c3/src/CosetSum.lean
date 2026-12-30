import WindowAgreement
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
noncomputable section
variable {A : Type} [Group A] {d : ℕ} (t : Fin d → A)

def cosetSum : End ℂ (A → ℂ) where
  toFun f g := ∑ i, f (g*t i)
  map_add' f g := by ext; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext; simp [Finset.mul_sum]

variable [TopologicalSpace A] [IsTopologicalGroup A] {Γ Ξ K : Subgroup A}

theorem coset_period (hs : StableCosets t K) (hk : IsCompact (K : Set A))
    (ho : IsOpen (K : Set A)) {f : A → ℂ} (hf : PeriodicLevel Γ Ξ K f) :
    PeriodicLevel Γ Ξ K (cosetSum t f) := by
  obtain ⟨inv,s,fin,h⟩ := hf
  constructor
  · intro a ha b hb g u hu
    obtain ⟨p,hp⟩ := hs u hu
    change ∑ i, f (a*b*g*u*t i) = ∑ i, f (g*t i)
    rw [← Equiv.sum_comp p (fun i => f (g*t i))]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨w,hw,he⟩ := hp i
    rw [mul_assoc _ u,he,← mul_assoc _ _ w,mul_assoc (a*b) g,inv a ha b hb _ w hw]
  · let C := Set.image2 (fun u i => u * (t i)⁻¹) (K : Set A) Set.univ
    have hc : IsCompact C := by
      rw [show C = (fun p : A × Fin d => p.1 * (t p.2)⁻¹) '' ((K : Set A) ×ˢ Set.univ) from
        by
          ext a
          constructor
          · rintro ⟨x,hx,i,hi,rfl⟩;exact ⟨(x,i),⟨hx,hi⟩,rfl⟩
          · rintro ⟨⟨x,i⟩,⟨hx,hi⟩,rfl⟩;exact ⟨x,hx,i,hi,rfl⟩]
      exact (hk.prod isCompact_univ).image (continuous_fst.mul
        ((continuous_of_discreteTopology (f := t)).comp continuous_snd).inv)
    obtain ⟨r,hr,hr'⟩ := finiteCosetCover K ho hc
    refine ⟨Set.image2 (· * ·) s r,fin.image2 _ hr,?_⟩
    intro g hg
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i, f (g*t i) ≠ 0 from hg)
    obtain ⟨a,ha,b,hb,x,hx,u,hu,he⟩ := h _ hi
    obtain ⟨z,hz,w,hw,ew⟩ := hr' _ (show u * (t i)⁻¹ ∈ C from ⟨u,hu,i,Set.mem_univ _,rfl⟩)
    refine ⟨a,ha,b,hb,x*z,⟨x,hx,z,hz,rfl⟩,w,hw,?_⟩
    calc
      g = (g*t i)*(t i)⁻¹ := by simp
      _ = _ := by rw [he,mul_assoc _ u,ew];simp only [mul_assoc]
