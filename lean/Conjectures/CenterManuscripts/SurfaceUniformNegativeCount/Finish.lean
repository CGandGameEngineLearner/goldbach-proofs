import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Count
namespace Twig
noncomputable section

open SurfaceCore SurfaceDigitLength SIO SGrid

def Goal : Prop :=
  ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let ord := fun (A : Subring ℂ) => ∃ ω : ℂ, ω.im ≠ 0 ∧ IsIntegral ℤ ω ∧ ∃ a b : ℤ, ω^2+a*ω+b=0 ∧ ∀ z : ℂ, (z ∈ A ↔ ∃ x y : ℤ, z = x+y*ω); let Z := fun (e b : ℕ) (v : Fin 4 → ℂ) => MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0]) ![v 1,v 2,v 3] G = 0; let len := fun (b : ℕ) (z : ℂ) (t : ℕ) => (z=0 ∧ t=0) ∨ (0<t ∧ (b:ℝ)^(t-1) ≤ ‖z‖ ∧ ‖z‖ < (b:ℝ)^t); (∀ e b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, ord A → (W e ↔ ∃ v : (Fin 4 → ℂ), (∀ i, v i ∈ A) ∧ Z e b v ∧ ∃ t : ℕ, v 0 = t ∧ len b (v 3) t)) ∧ ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H → let S := {p : ℕ × ℕ × (Fin 4 → ℂ) | ¬ W p.1 ∧ 2 ≤ p.2.1 ∧ Z p.1 p.2.1 p.2.2 ∧ ‖p.2.2 3‖ ≤ H ∧ ∃ A : Subring ℂ, ord A ∧ ∀ i, p.2.2 i ∈ A}; S.Finite ∧ (S.ncard:ℝ) ≤ C*(1+Real.log H)^2

-- Portions adapted from jiazhenz026, SurfaceImaginaryOrders, commit 7db68c92 (Apache-2.0).

set_option maxHeartbeats 2500000 in
theorem result : Goal := by
  intro W hW
  obtain ⟨G,X,L,hg,hc,hB⟩ := get_cfg W hW.1
  have hD := Cfg.good hg
  obtain ⟨T0,htd,hcomp⟩ := witnesses hD X
  obtain ⟨C,r,hlift⟩ := lift_ofC L
  obtain ⟨D,hsep⟩ := spacing hg
  obtain ⟨R0,hR0⟩ := bigC_ev hD X hB
  let C2 := (pden X).natDegree + 1
  let rr := power r
  have hrr' : r ≤ rr := by unfold rr power; omega
  have hrr1 : 1 ≤ rr := by unfold rr power; omega
  let C' := T0 + ⌈R0⌉₊ + C * (1 + C2) ^ rr * 4 ^ rr + mult D C r + 1
  have hC1 : 1 ≤ C' := by unfold C'; omega
  have hT0C : T0 ≤ C' := by unfold C'; omega
  have hmult : mult D C r ≤ C' := by unfold C'; omega
  have hR0C : R0 ≤ (C':ℝ) := (Nat.le_ceil R0).trans (Nat.cast_le.mpr (by unfold C';omega))
  have hbig : ∀ T : ℂ, (C':ℝ) ≤ ‖T‖ → BigC G.data X C2 T :=
    fun T hT => hR0 T (hR0C.trans hT)
  have hCC : (C : ℝ) * (1 + C2) ^ rr * 4 ^ rr < C' := by
    have : C * (1 + C2) ^ rr * 4 ^ rr < C' := by unfold C';omega
    exact_mod_cast this
  refine ⟨MvPolynomial.map (phiS C' rr) (pdOf X).P, by
    rw [totalDegree_phiS C' rr hC1 hrr1]; exact htd, ?_⟩
  dsimp only
  constructor
  · intro e b hb A hA
    obtain ⟨ω, him, -, a, b', heq, hm⟩ := hA
    let q : Qd := ⟨ω, a, b', him, heq⟩
    have hm' : ∀ z : ℂ, z ∈ A ↔ ∃ x y : ℤ, z = x + y * q.ω := hm
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    refine ⟨fun hWe => ?_, fun ⟨v, hv, hZ, t, ht, hlen⟩ => ?_⟩
    · obtain ⟨x, y, z, hz⟩ := complete_exists (rr := rr) hT0C e b hb (hcomp e hWe)
      refine ⟨![((dig b z : ℕ) : ℂ), (x : ℂ), (y : ℂ), (z : ℂ)], ?_, ?_, dig b z, rfl, ?_⟩
      · intro i; fin_cases i
        · simpa using int_memA hm' ((dig b z : ℕ) : ℤ)
        · exact int_memA hm' x
        · exact int_memA hm' y
        · exact int_memA hm' z
      · rw [Z_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [Tc_int, evPC_int, hz]; simp
      · simpa using len_of_dig b hb z
    · rw [Z_eq] at hZ
      have hvO : ∀ i, IsO q (v i) := fun i => memA_O hm' (hv i)
      have hu := two_mul_add_one_ne hm' (hv 0)
      obtain ⟨hTb, hTlow, hTC⟩ := Tc_lower C' rr hC1 hrr1 e b (hvO 0) hu
      set T := Tc C' rr e b (v 0) with hT
      have hTO : IsO q T := tc_ring (hvO 0) _ _ _ _
      have he : (e : ℝ) ≤ ‖T‖ := by linarith [Nat.cast_nonneg (α := ℝ) b]
      obtain ⟨-,hWor⟩ := soundC hD X L hc hlift hTO (hbig T hTC) e he _ _ _
        (hvO 1) (hvO 2) (hvO 3) hZ
      have ht' : (t:ℝ) ≤ ‖v 0‖ := by rw [ht]; simp
      rcases hWor with hW' | ⟨n, h1, h2⟩
      · exact hW'
      · exfalso
        have hT1 : 1 < ‖T‖ := by linarith [Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) b]
        exact digit_contra (C := C) (C2 := C2) (r := r) (rr := rr) (n := n) (t := t) (e := e)
          (C' := C') hrr' (show (b : ℝ) ≤ ‖T‖ by linarith [Nat.cast_nonneg (α := ℝ) e])
          hb1 hT1 (norm_nonneg _) ht' hTlow hCC h1 h2 (max_le_of_len b hb hlen)
  · refine ⟨600 * total * (C2+2:ℝ)^2, by have := total_pos; positivity, ?_⟩
    intro H hH
    apply count_indexed (G := G) (Y := X) (m := C') (r := r) (c := C2) (H := H)
    rintro p ⟨hneg, -, hz, hh, A, ⟨ω, him, -, a, b, heq, ha⟩, hv⟩
    let q : Qd := ⟨ω,a,b,him,heq⟩
    rw [Z_eq] at hz
    exact to_index hg hc hlift hsep hmult hC1 hbig hH hneg hz hh (A := A) (q := q) ha hv

end
end Twig
