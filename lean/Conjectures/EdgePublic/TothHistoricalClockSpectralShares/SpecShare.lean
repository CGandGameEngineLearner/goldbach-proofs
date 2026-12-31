import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SpecFinite
import Conjectures.EdgePublic.TothClockVarianceShares

noncomputable section
namespace HC10.Sp
open MeasureTheory Finset Filter Topology

variable {b m : ℕ}

abbrev Support (m : ℕ) := {S : Finset (Fin m) // S ≠ ∅}
def dim (m : ℕ) := Fintype.card (Support m)
def idx (m : ℕ) (j : Fin (dim m)) : Finset (Fin m) := ((Fintype.equivFin (Support m)).symm j).val

lemma idx_ne (j : Fin (dim m)) : idx m j ≠ ∅ := ((Fintype.equivFin (Support m)).symm j).property

lemma idx_sum (f : Finset (Fin m) → ℝ) (h0 : f ∅ = 0) :
    ∑ j : Fin (dim m), f (idx m j) = ∑ S, f S := by
  have he : ∑ j : Fin (dim m), f (idx m j) = ∑ S : Support m, f S.val :=
    (Fintype.equivFin (Support m)).symm.sum_comp (fun B => f B.val)
  rw [he, ← sum_subtype (p := fun S : Finset (Fin m) => S ≠ ∅)
    (univ.erase ∅) (fun _ => by simp) f]
  have h := sum_erase_add _ f (mem_univ (∅ : Finset (Fin m)))
  rw [h0,add_zero] at h
  exact h

def nc (c : Fin m → Fin b) (B : Finset (Fin m)) (i : Fin b) :=
  (B.filter (fun j => c j = i)).card

lemma nc_total (c : Fin m → Fin b) (B : Finset (Fin m)) :
    (∑ i, nc c B i) = B.card := by
  simpa only [nc, mem_univ,filter_true_of_mem (fun _ _ => trivial)]
    using sum_card_fiberwise_eq_card_filter B univ c

lemma nc_t (c : Fin m → Fin b) (B : Finset (Fin m)) (t : Fin b → ℝ) (D : ℝ) :
    (∑ i, t i * ((nc c B i:ℝ) / D)) = ∑ j ∈ B, t (c j)/D := by
  rw [← Finset.sum_fiberwise' B c (fun i => t i / D)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const, nsmul_eq_mul]
  unfold nc
  ring

lemma nc_ratio (c : Fin m → Fin b) (B : Finset (Fin m)) (i : Fin b) {D : ℝ}
    (hd : 0 < D) :
    ((nc c B i:ℝ)/D) / (∑ j, (nc c B j:ℝ)/D) = (nc c B i:ℝ)/B.card := by
  rw [← sum_div, ← Nat.cast_sum, nc_total, div_div_div_cancel_right₀ hd.ne']

variable {m : ℕ → ℕ}

def test (c : ∀ l, Fin (m l) → Fin b) (p : ∀ l, Finset (Fin (m l)) → ℝ)
    (D : ℕ → ℝ) (w : ℝ → ℝ) (a : Fin b → ℝ) (lam : ℝ) (h : (Fin b → ℝ) → ℝ) :=
  Tendsto (fun l => ∑ B, p l B * h (fun i => nc (c l) B i / D l))
    atTop (𝓝 (∫ s in (0:ℝ)..2, w s*h (fun i => 2*lam*s*a i)))

def done (c : ∀ l, Fin (m l) → Fin b) (p : ∀ l, Finset (Fin (m l)) → ℝ)
    (D : ℕ → ℝ) (w : ℝ → ℝ) (a : Fin b → ℝ) (lam : ℝ) :=
  (∀ᶠ l in atTop, ∑ B, p l B = 1) ∧
  (∀ k : ℕ, ∃ C : ℝ, ∀ᶠ l in atTop,
    (∑ B : Finset (Fin (m l)), p l B*(B.card.descFactorial k:ℝ)) ≤ C*(D l)^k) ∧
  (∀ h, Continuous h → (∃ C, ∀ x, |h x| ≤ C) → test c p D w a lam h) ∧
  (∀ k : Fin b → ℕ, test c p D w a lam (fun x => ∏ i, x i^k i)) ∧
  ∀ i, Tendsto (fun l => ∑ B, p l B*|(nc (c l) B i:ℝ)/B.card-a i|) atTop (𝓝 0)

lemma conclude {a : Fin b → ℝ} {lam : ℝ} {w : ℝ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (has : ∑ i, a i = 1) (hlam : 0 < lam)
    (hw : ∀ x, 0 ≤ w x) (hi : IntegrableOn w (Set.Icc (0:ℝ) 2)) (hw1 : (∫ s in (0:ℝ)..2, w s) = 1)
    (c : ∀ l, Fin (m l) → Fin b) (p : ∀ l, Finset (Fin (m l)) → ℝ) (D : ℕ → ℝ)
    (hD : ∀ l, 0 < D l) (hd : Tendsto D atTop atTop) (L : ℕ)
    (hp0 : ∀ l, p l ∅ = 0)
    (hp : ∀ l, L ≤ l → (∀ B, 0 ≤ p l B) ∧ ∑ B, p l B = 1)
    (hm : ∀ k : ℕ, ∃ C : ℝ, ∀ l, L ≤ l →
      (∑ B : Finset (Fin (m l)), p l B*(B.card.descFactorial k:ℝ)) ≤ C*(D l)^k)
    (hl : ∀ t : Fin b → ℝ, (∀ i, 0 ≤ t i) →
      test c p D w a lam (fun x => Real.exp (-(∑ i, t i*x i)))) :
    done c p D w a lam := by
  let M l := dim (m (l+L))
  let P := fun (l : ℕ) (j : Fin (M l)) => p (l+L) (idx (m (l+L)) j)
  let N := fun (l : ℕ) (j : Fin (M l)) => nc (c (l+L)) (idx (m (l+L)) j)
  let D' l := D (l+L)
  have hp' (l : ℕ) : 0 < D' l ∧ (∀ j, 0 ≤ P l j ∧ 0 < ∑ i, N l j i) ∧ ∑ j, P l j = 1 := by
    have hh := hp (l+L) (Nat.le_add_left _ _)
    refine ⟨hD _, ?_, (idx_sum (p (l+L)) (hp0 (l+L))).trans hh.2⟩
    intro j
    refine ⟨hh.1 _,?_⟩
    unfold N
    rw [nc_total]
    exact card_pos.mpr (nonempty_iff_ne_empty.mpr (idx_ne (m := m (l+L)) j))
  have hm' (k : ℕ) : ∃ C : ℝ, ∀ l, (∑ j, P l j * (((∑ i, N l j i).descFactorial k : ℕ) : ℝ))
      ≤ C*(D' l)^k := by
    obtain ⟨C,hC⟩ := hm k
    refine ⟨C,fun l => ?_⟩
    simp only [P,N,nc_total]
    rw [idx_sum (fun B => p (l+L) B * (B.card.descFactorial k : ℝ)) (by simp [hp0])]
    exact hC (l+L) (Nat.le_add_left _ _)
  let cv := fun h : (Fin b → ℝ) → ℝ =>
    Tendsto (fun l => ∑ j, P l j * h (fun i => N l j i / D' l)) atTop
      (𝓝 (∫ s in (0:ℝ)..2, w s*h (fun i => 2*lam*s*a i)))
  have eqv (h : (Fin b → ℝ) → ℝ) : cv h ↔ test c p D w a lam h := by
    let X l B := p l B * h (fun i => (nc (c l) B i : ℝ) / D l)
    have hx (l : ℕ) : ∑ j, P l j * h (fun i => N l j i / D' l) = ∑ B, X (l+L) B :=
      idx_sum (X (l+L)) (by simp [X,hp0])
    simp only [cv,hx]
    exact tendsto_add_atTop_iff_nat (f := fun l => ∑ B, X l B) L
  have hd' : Tendsto D' atTop atTop := hd.comp (tendsto_add_atTop_nat L)
  obtain ⟨h1,h2,h3⟩ := Conjectures.EdgePublic.TothClockVarianceShares
    b a lam w ha has hlam hw hi hw1 M P N D' hp' hd' hm'
    (fun t ht => (eqv (fun x => Real.exp (-(∑ i, t i*x i)))).mpr (hl t ht))
  refine ⟨(eventually_ge_atTop L).mono (fun l h => (hp l h).2), ?_,
    fun h hcont hb => (eqv h).mp (h1 h hcont hb), fun k => (eqv (fun x => ∏ i, x i^k i)).mp (h2 k), ?_⟩
  · intro k
    obtain ⟨C,hC⟩ := hm k
    exact ⟨C,(eventually_ge_atTop L).mono hC⟩
  · intro i
    apply (tendsto_add_atTop_iff_nat L).mp
    refine (h3 i).congr (fun l => ?_)
    dsimp only [N, P]
    simp_rw [nc_ratio (c (l+L)) _ i (hp' l).1]
    exact idx_sum (fun B => p (l+L) B * |(nc (c (l+L)) B i:ℝ)/B.card-a i|) (by simp [hp0])

end HC10.Sp
end
