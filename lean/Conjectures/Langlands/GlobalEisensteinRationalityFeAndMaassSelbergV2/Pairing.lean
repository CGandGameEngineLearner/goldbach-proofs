import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Boundary

namespace GlobalEis
open Function
open scoped Classical
noncomputable section
variable {G I : Type} {h : G → ℤ} {lift : I → G → G} {tw : Family G}
  {Q : Polynomial ℂ} {f : G → ℂ} {S : Finset ℤ} {v : ℤ → G → ℂ}
  {T : ℂ → ℂ} {w : G → ℂ} {J : G → Type} {move : ∀ g, J g → G}
  {U V : Submodule ℂ (G → ℂ)}

def pairing (Q : Polynomial ℂ) (h : G → ℤ) (lift : I → G → G) (tw : Family G)
    (w : G → ℂ) (move : ∀ g, J g → G) (V : Submodule ℂ (G → ℂ)) (f : G → ℂ) :=
  ∃ (S : Finset ℤ) (v : ℤ → G → ℂ), (∀ i ∈ S, v i ∈ V) ∧
    mirror Q h lift tw f S v ∧ boundary Q h lift tw w move f S v

lemma packet_mem (Q : Polynomial ℂ) (z : ℂ) (hv : ∀ i ∈ S, v i ∈ V) :
    packetValue Q S v z ∈ V :=
  V.sum_mem (fun i hi => V.smul_mem _ (hv i hi))

lemma packet_E (fac : ∀ f x, tw f 0 x = w x * f x)
    (sm : ∀ g ∈ V, summableSlices h lift tw g)
    (reg : ∀ g ∈ V, regular Q h lift tw g)
    {s : ℂ} (hn : Q.eval (T s) ≠ 0) (z : ℂ) (hv : ∀ i ∈ S, v i ∈ V) :
    continued T Q h lift tw (packetValue Q S v z) s =
      ∑ i ∈ S, (z^i / Q.eval z) • continued T Q h lift tw (v i) s := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [packetValue,Finset.sum_empty]
    exact continued_zero fac hn h lift
  | @insert i S hi ih =>
    have hh : ∀ j ∈ S, v j ∈ V := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    have hp := packet_mem Q z hh
    have hvi := hv i (Finset.mem_insert_self _ _)
    rw [show packetValue Q (insert i S) v z =
      (z^i / Q.eval z) • v i + packetValue Q S v z from Finset.sum_insert hi,
      Finset.sum_insert hi,continued_combine fac (sm _ hvi) (sm _ hp)
        (reg _ hvi) (reg _ hp) hn,ih hh]

lemma pairing.reflection (e : pairing Q h lift tw w move V f)
    (ht : ∀ s, T s ≠ 0) (hi : ∀ s, T (-s) = (T s)⁻¹)
    (hw : ∀ x, w x ≠ 0) (fac : ∀ f x, tw f 0 x = w x * f x)
    (rf : regular Q h lift tw f)
    (sm : ∀ g ∈ V, summableSlices h lift tw g)
    (reg : ∀ g ∈ V, regular Q h lift tw g) :
    let E := continued T Q h lift tw
    Reflected T Q E (recover T h move w E) V f := by
  obtain ⟨S,v,hv,em,eb⟩ := e
  intro E s hn hn'
  unfold E
  rw [eb.value rf hw (ht s) hn]
  refine ⟨packet_mem _ _ hv,?_⟩
  rw [packet_E fac sm reg hn' (T s) hv]
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,continued,ite_eq_right hn,ite_eq_right hn']
  have eq := em.transform rf (fun i h => reg _ (hv i h)) x (ht s)
  rw [← hi s] at eq
  change (∑ i ∈ S, (T s ^ i / Q.eval (T s)) *
    (fourier (defect Q h lift tw (v i) x) (T (-s)) / Q.eval (T (-s)))) =
    fourier (defect Q h lift tw f x) (T s) / Q.eval (T s)
  apply (mul_right_inj' hn').mp
  apply (mul_right_inj' hn).mp
  rw [Finset.mul_sum,Finset.mul_sum, mul_left_comm _ (Q.eval (T (-s))),
    mul_div_cancel₀ _ hn,eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

lemma pair_criterion {S₁ S₂ : Finset (G → ℂ)}
    (gen₁ : Submodule.span ℂ (S₁ : Set (G → ℂ)) = U)
    (gen₂ : Submodule.span ℂ (S₂ : Set (G → ℂ)) = V)
    (ht : ∀ s, T s ≠ 0) (hi : ∀ s, T (-s) = (T s)⁻¹)
    (hw : ∀ x, w x ≠ 0) (fac : ∀ f x, tw f 0 x = w x * f x)
    (low : ∀ f, f ∈ U ∨ f ∈ V → lower h lift tw f)
    (sm : ∀ f, f ∈ U ∨ f ∈ V → summableSlices h lift tw f)
    (p₁ : ∀ f ∈ S₁, pairing Q h lift tw w move V f)
    (p₂ : ∀ f ∈ S₂, pairing Q h lift tw w move U f) :
    let E := continued T Q h lift tw
    let B := recover T h move w E
    (∀ f ∈ S₁, regular Q h lift tw f ∧ Reflected T Q E B V f) ∧
    (∀ f ∈ S₂, regular Q h lift tw f ∧ Reflected T Q E B U f) := by
  have mem₁ (f) (hf : f ∈ S₁) : f ∈ U := gen₁ ▸ Submodule.subset_span (show f ∈ (S₁ : Set _) from hf)
  have mem₂ (f) (hf : f ∈ S₂) : f ∈ V := gen₂ ▸ Submodule.subset_span (show f ∈ (S₂ : Set _) from hf)
  have sm₁ := fun g (hg : g ∈ U) => sm _ (.inl hg)
  have sm₂ := fun g (hg : g ∈ V) => sm _ (.inr hg)
  have r₁ : ∀ f ∈ U, regular Q h lift tw f := by
    apply extend_regular fac gen₁ sm₁
    intro f hf
    obtain ⟨S,v,hv,e,_⟩ := p₁ f hf
    exact e.regular (low _ (.inl (mem₁ f hf))) (fun i hi => low _ (.inr (hv i hi)))
  have r₂ : ∀ f ∈ V, regular Q h lift tw f := by
    apply extend_regular fac gen₂ sm₂
    intro f hf
    obtain ⟨S,v,hv,e,_⟩ := p₂ f hf
    exact e.regular (low _ (.inr (mem₂ f hf))) (fun i hi => low _ (.inl (hv i hi)))
  exact ⟨fun f hf => ⟨r₁ _ (mem₁ _ hf),(p₁ f hf).reflection ht hi hw fac (r₁ _ (mem₁ _ hf)) sm₂ r₂⟩,
    fun f hf => ⟨r₂ _ (mem₂ _ hf),(p₂ f hf).reflection ht hi hw fac (r₂ _ (mem₂ _ hf)) sm₁ r₁⟩⟩

end
end GlobalEis