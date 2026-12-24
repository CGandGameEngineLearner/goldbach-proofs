import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.HeightFlags

/- Four primitive fifth roots and both signs of a square-root ratio.
   Adding the reciprocals supplies an invariant finite set of at most sixteen points. -/

namespace M25.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

noncomputable section

def theta {K : Type*} [Field K] (z : K) (i : Fin 4) : K := z ^ (i.val+1)

lemma theta_primitive {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 5)
    (i : Fin 4) : IsPrimitiveRoot (theta z i) 5 :=
  hz.pow_of_coprime _ (by fin_cases i <;> decide)

lemma theta_exhaust {K : Type*} [Field K] {z t : K} (hz : IsPrimitiveRoot z 5)
    (ht : IsPrimitiveRoot t 5) : ∃ i : Fin 4, theta z i = t := by
  obtain ⟨j,hj,e⟩ := hz.eq_pow_of_pow_eq_one ht.pow_eq_one
  have h0 : j ≠ 0 := by
    intro h
    rw [h,pow_zero] at e
    exact ht.ne_one (by decide) e.symm
  refine ⟨⟨j-1,by omega⟩,?_⟩
  change z^(j-1+1) = t
  rwa [Nat.sub_add_cancel (by omega)]

structure Cover (x y : ℤ) where
  z : Qbar
  hz : IsPrimitiveRoot z 5
  u : Fin 4 → Qbar
  v : Fin 4 → Qbar
  hu : ∀ i, (u i)^2 = (1+theta z i)*atom x y ((theta z i)^2)
  hv : ∀ i, (v i)^2 = atom x y ((theta z i)^3)

variable {x y : ℤ}

lemma cover_exists (x y : ℤ) : Nonempty (Cover x y) := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 5
  choose u hu using fun i : Fin 4 =>
    IsAlgClosed.exists_pow_nat_eq ((1+theta z i)*atom x y ((theta z i)^2)) (by decide : 0 < 2)
  choose v hv using fun i : Fin 4 =>
    IsAlgClosed.exists_pow_nat_eq (atom x y ((theta z i)^3)) (by decide : 0 < 2)
  exact ⟨⟨z,hz,u,v,hu,hv⟩⟩

lemma l2 : log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]

lemma l16 : log 16 ≤ 14/5 := by
  rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
  norm_num
  linarith only [l2]

namespace Cover

variable (c : Cover x y)

def top (j : Fin 4 × Bool) : Qbar := sign j.2 (c.u j.1)
def bot (j : Fin 4 × Bool) : Qbar := c.v j.1
def ratio (j : Fin 4 × Bool) : Qbar := c.top j / c.bot j

lemma ht (i : Fin 4) : IsPrimitiveRoot (theta c.z i) 5 := theta_primitive c.hz i

lemma top_sq (j : Fin 4 × Bool) :
    (c.top j)^2 = (1+theta c.z j.1) * atom x y ((theta c.z j.1)^2) := by
  unfold top sign
  split <;> simpa only [neg_sq] using c.hu j.1

lemma ratio_sq (j : Fin 4 × Bool) :
    (c.ratio j)^2 = (1+theta c.z j.1) * atom x y ((theta c.z j.1)^2) /
      atom x y ((theta c.z j.1)^3) := by
  rw [ratio,div_pow,c.top_sq,bot,c.hv]

lemma top_ne (hf : 0 < form x y) (j : Fin 4 × Bool) : c.top j ≠ 0 := by
  have ht' := c.ht j.1
  intro h
  have hz := congrArg (fun a : Qbar => a^2) h
  rw [zero_pow (by decide : 2 ≠ 0)] at hz
  rw [c.top_sq] at hz
  exact mul_ne_zero (one_add_ne ht') (atom_ne hf (ht'.pow_of_coprime 2 (by decide))) hz

lemma bot_ne (hf : 0 < form x y) (j : Fin 4 × Bool) : c.bot j ≠ 0 := by
  intro h
  have hz := congrArg (fun a : Qbar => a^2) h
  rw [zero_pow (by decide : 2 ≠ 0)] at hz
  rw [bot,c.hv] at hz
  exact atom_ne hf ((c.ht j.1).pow_of_coprime 3 (by decide)) hz

lemma safe (hf : 0 < form x y) (j : Fin 4 × Bool) :
    c.ratio j ≠ 0 ∧ (c.ratio j)^2 ≠ 1 := by
  refine ⟨div_ne_zero (c.top_ne hf j) (c.bot_ne hf j),?_⟩
  intro he
  rw [ratio,div_pow,div_eq_iff (pow_ne_zero 2 (c.bot_ne hf j)),one_mul] at he
  have h := pair_sq (c.top_sq j) (c.hv j.1)
  unfold bot at he
  rw [he,sub_self] at h
  exact mul_ne_zero ((c.ht j.1).ne_zero (by decide)) (atom_ne hf (c.ht j.1)) h.symm

lemma mapped (σ : Qbar →+* Qbar) (j : Fin 4 × Bool) : ∃ k, c.ratio k = σ (c.ratio j) := by
  obtain ⟨i,hi⟩ := theta_exhaust c.hz ((c.ht j.1).map_of_injective σ.injective)
  have he : (σ (c.ratio j))^2 = (c.ratio (i,true))^2 := by
    rw [← map_pow,c.ratio_sq,c.ratio_sq]
    simp only [atom,map_div₀,map_mul,map_add,map_one,map_intCast,map_pow,hi]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨(i,true),h.symm⟩
  · refine ⟨(i,false),?_⟩
    rw [h]
    exact neg_div _ _

def orbit : Finset Qbar := by
  classical
  exact Finset.univ.image c.ratio ∪ Finset.univ.image (fun j => (c.ratio j)⁻¹)

lemma mem {t : Qbar} :
    t ∈ c.orbit ↔ (∃ j, c.ratio j = t) ∨ (∃ j, (c.ratio j)⁻¹ = t) := by
  classical
  simp [orbit]

lemma mem_top (j : Fin 4 × Bool) : c.top j / c.bot j ∈ c.orbit := c.mem.mpr (.inl ⟨j,rfl⟩)

lemma card : c.orbit.card ≤ 16 := by
  classical
  unfold orbit
  refine (Finset.card_union_le ..).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
  simp

lemma stable (w : Qbar) : inverseStable w c.orbit := by
  intro t ht σ
  rcases c.mem.mp ht with ⟨j,rfl⟩|⟨j,rfl⟩
  · obtain ⟨k,hk⟩ := c.mapped σ j
    rw [← hk]
    exact ⟨fun _ => c.mem.mpr (.inl ⟨k,rfl⟩),fun _ => c.mem.mpr (.inr ⟨k,rfl⟩)⟩
  · obtain ⟨k,hk⟩ := c.mapped σ j
    rw [map_inv₀,← hk,inv_inv]
    exact ⟨fun _ => c.mem.mpr (.inr ⟨k,rfl⟩),fun _ => c.mem.mpr (.inl ⟨k,rfl⟩)⟩

lemma avoids (hf : 0 < form x y) (t : Qbar) (ht : t ∈ c.orbit) :
    t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
  have hh : t ≠ 0 ∧ t^2 ≠ 1 := by
    rcases c.mem.mp ht with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact c.safe hf j
    · obtain ⟨h0,h1⟩ := c.safe hf j
      refine ⟨inv_ne_zero h0,?_⟩
      intro h
      rw [inv_pow] at h
      exact h1 (by rw [← inv_inv ((c.ratio j)^2),h,inv_one])
  exact ⟨hh.1,fun h => hh.2 (by rw [h];norm_num),fun h => hh.2 (by rw [h];norm_num)⟩

lemma pair_map {K : Type*} [Field K] (σ : Qbar →+* K) (i : Fin 4) :
    (σ (c.u i))^2 = (1+theta (σ c.z) i) * atom x y ((theta (σ c.z) i)^2) ∧
    (σ (c.v i))^2 = atom x y ((theta (σ c.z) i)^3) := by
  rw [← map_pow,← map_pow σ (c.v i),c.hu,c.hv]
  simp only [theta,atom,map_add,map_mul,map_pow,map_intCast,map_one,and_self]

lemma arch (hxy : |y| < |x|) (j : Fin 4 × Bool) (σ : Qbar →+* ℂ) :
    log (‖σ (c.top j)‖ ^ ((2:ℝ)/Shape.square.n) + ‖σ (c.bot j)‖ ^ ((2:ℝ)/Shape.square.n))
      ≤ log |(x:ℝ)| / 2 + 3/2 := by
  have hx : 0 < |(x:ℝ)| := by exact_mod_cast lt_of_le_of_lt (abs_nonneg y) hxy
  have hy : |(y:ℝ)| < |(x:ℝ)| := by exact_mod_cast hxy
  have ht' : ‖theta (σ c.z) j.1‖ = 1 :=
    (theta_primitive (c.hz.map_of_injective σ.injective) j.1).norm'_eq_one (by decide)
  have hA (k : ℕ) : ‖atom x y ((theta (σ c.z) j.1)^k)‖ ≤ 2*|(x:ℝ)| := by
    unfold atom
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_pow,ht',one_pow,mul_one,Complex.norm_intCast,Complex.norm_intCast]
    linarith only [hy]
  obtain ⟨hu,hv⟩ := c.pair_map σ j.1
  have hs : ‖σ (c.top j)‖ = ‖σ (c.u j.1)‖ := by
    unfold top sign
    split <;> simp
  have h1 : ‖σ (c.top j)‖^2 ≤ 4*|(x:ℝ)| := by
    rw [hs,← norm_pow,hu,norm_mul]
    have he : ‖1 + theta (σ c.z) j.1‖ ≤ 2 :=
      (norm_add_le ..).trans (by rw [norm_one,ht'];norm_num)
    exact (mul_le_mul he (hA 2) (norm_nonneg _) (by norm_num)).trans (by linarith)
  have h2 : ‖σ (c.bot j)‖^2 ≤ 2*|(x:ℝ)| := by
    rw [bot,← norm_pow,hv]
    exact hA 3
  have hn : σ (c.top j) ≠ 0 := by
    intro h
    exact c.top_ne (form_pos hxy) j (σ.injective (h.trans (map_zero σ).symm))
  have hp : 0 < ‖σ (c.top j)‖ + ‖σ (c.bot j)‖ :=
    by exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hn) (norm_nonneg _)
  have hh : (‖σ (c.top j)‖ + ‖σ (c.bot j)‖)^2 ≤ 16*|(x:ℝ)| := by
    nlinarith only [h1,h2,hx,sq_nonneg (‖σ (c.top j)‖ - ‖σ (c.bot j)‖)]
  have hl := log_le_log (pow_pos hp 2) hh
  rw [log_pow,log_mul (by norm_num) hx.ne'] at hl
  norm_num [Shape.n] at hl ⊢
  linarith only [hl,l16]

end Cover

end

end M25.Height
