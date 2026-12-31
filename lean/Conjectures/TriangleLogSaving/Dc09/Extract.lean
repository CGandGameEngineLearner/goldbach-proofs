import Conjectures.TriangleLogSaving.Dc09.Wedge
import Conjectures.TriangleLogSaving.Dc03

-- Uses the verified DC03 alternating paths theorem by pacholigoooo.
noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem dcScale (g : Region K Z N D X V d δ u) :
    1024 ≤ N ∧ (2*D < N/2 ∧ 2^(K-1)*(N/2) ≤ D^2 ∧ D^2 < 2^K*(N/2)) ∧
    √((2:ℝ)^(K-1)*((N/2:ℕ):ℝ)) = d ∧ ((N/2:ℕ):ℝ)/d = V := by
  have he : 2*(N/2) = N := by obtain ⟨r,hr⟩ := g.even; omega
  have hx : ((N/2:ℕ):ℝ) = X := by
    have eq : 2*((N/2:ℕ):ℝ) = N := by exact_mod_cast he
    linarith [g.half]
  have hd : 200 ≤ d := by linarith [g.wide, g.gap]
  have hN : 1024 ≤ N := by
    have hD : 200 ≤ D := by exact_mod_cast hd.trans g.low
    have := g.lowD
    omega
  have hsq : (2:ℝ)^(K-1)*((N/2:ℕ):ℝ) = d^2 := by
    rw [hx, ← g.prod, ← mul_assoc, ← g.dy, sq]
  refine ⟨hN, ⟨by have := g.lowD; omega, ?_, ?_⟩, ?_, ?_⟩
  · have h : (2:ℝ)^(K-1)*((N/2:ℕ):ℝ) ≤ (D:ℝ)^2 := by
      rw [hsq]
      exact pow_le_pow_left₀ (by linarith) g.low _
    exact_mod_cast h
  · have eq : (2:ℝ)^K = 2*2^(K-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ K by have := g.k; omega)]
    have h : (D:ℝ)^2 < (2:ℝ)^K*((N/2:ℕ):ℝ) := by
      rw [eq, mul_assoc, hsq]
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg D) g.high 2
      nlinarith
    exact_mod_cast h
  · rw [hsq, Real.sqrt_sq (by linarith)]
  · rw [hx, ← g.prod, mul_div_cancel_right₀ _ (by linarith : d ≠ 0)]

theorem extractDC (g : Region K Z N D X V d δ u) {t : ℕ} (ht : hit N K D t) :
    ∃ v : ℕ → ℕ → ℕ,
    (∀ j < t, D < v j 0 ∧ D < v j (2*K+1) ∧
      (∀ i ≤ 2*K+1, (v j i).Prime ∧ v j i ≤ Z) ∧
      ∀ i < 2*K+1, height V d i (v j i) ≤ height V d (i+1) (v j (i+1)) ∧
        v j i * v j (i+1) ∈ fine N) ∧
    Set.InjOn (fun z : ℕ × ℕ => v z.1 z.2 * v z.1 (z.2+1))
      (↑(range t ×ˢ range (2*K+1))) := by
  obtain ⟨S,T,hs,ht,hd,hm,hp,hg,hg',hcs,hct⟩ := ht
  obtain ⟨hn,hdk,hd',hv'⟩ := dcScale g
  have hk : 1 ≤ K := by have := g.k; omega
  have hh := Conjectures.TriangleLogSaving.Dc03 N D K hk hn g.even hdk S T t
    hs ht hd hm hp hg hg' hcs hct
  dsimp only at hh
  rw [hd', hv'] at hh
  obtain ⟨v,hv,hi,_⟩ := hh
  refine ⟨v, ?_, hi⟩
  intro j hj
  obtain ⟨h₀,h₁,hp,_,he⟩ := hv j hj
  refine ⟨h₀,h₁,?_,?_⟩
  · intro i hi
    obtain ⟨hpr,ha,hb⟩ := hp i hi
    change 0 ≤ height V d i (v j i) at ha
    change height V d i (v j i) ≤ H at hb
    have hh := (scaleH g hi (by linarith [g.up] : -u ≤ height V d i (v j i))
      (by linarith [g.up])).2
    rw [heq g.toSite _ hpr.pos] at hh
    exact ⟨hpr, by exact_mod_cast hh.trans (upperH g)⟩
  · intro i hi
    obtain ⟨h,m⟩ := he i hi
    refine ⟨h, ?_⟩
    split at m
    · exact ht m
    · exact hs m

end Dike
