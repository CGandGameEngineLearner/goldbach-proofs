import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup010

-- Bridge
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {n m p N k : ℕ} {χ : DirichletCharacter ℂ N}
  {a : ℕ → ℂ} {F : ℂ → ℂ} {μ : ℤ → ℂ}

lemma special (hp : p.Coprime m) :
    ∃ u s : ℤ, (p:ℤ)*s-u*m = 1 := by
  refine ⟨-p.gcdB m,p.gcdA m,?_⟩
  have he := Nat.gcd_eq_gcd_ab p m
  rw [hp.gcd_eq_one,Nat.cast_one] at he
  linear_combination -he

lemma dilation_gamma (f : Form N k χ a) (hd : N ∣ m) {u s : ℤ}
    (he : (p:ℤ)*s-u*m = 1) (hp : 0 < p) (z : ℍ) :
    series a (((p*s*(z:ℂ)+u)/(m*z+1))/p) =
      χ p * (p:ℂ)^k * (m*z+1)^k * series a (p*z) := by
  have : NeZero p := ⟨hp.ne'⟩
  have h := f.modular s u (m:ℤ) p (by rw [mul_comm]; exact he) (by exact_mod_cast hd)
    _ (dil_pos p z.im_pos)
  rw [Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,
    show (m:ℂ)*(p*(z:ℂ))+p = p*(m*(z:ℂ)+1) by ring,mul_pow,
    ← mul_assoc (χ _)] at h
  rw [← h]
  congr 1
  rw [div_div]
  ring

lemma dot_bridge [NeZero n] [NeZero p] (f : Form N k χ a) (hd : N ∣ m)
    (hp : p.Coprime m) (hn : p*m ∣ n) (hG : Nice n k F)
    (hg : Rule m k μ F) (hμ : μ 1 = 1) :
    dot n k (lower p (series a)) F =
      (χ p * (p:ℂ)^k) * dot n k (raise p (series a)) F := by
  have hd' : p*N ∣ n := dvd_trans (Nat.mul_dvd_mul_left _ hd) hn
  obtain ⟨u,s,he⟩ := special hp
  let g : SL := ⟨!![(p:ℤ)*s,u;m,1],by simpa [Matrix.det_fin_two] using he⟩
  refine dot_move (nice_lower f hd') hG (nice_raise f hd') hG g _ fun z => ?_
  have h : lower p (series a) (g • z : ℍ) =
      χ p * (p:ℂ)^k * (denom g z)^k * raise p (series a) z := by
    rw [lower,raise,image_eq,top,ModularGroup.denom_apply]
    change series a (((↑((p:ℤ)*s)*(z:ℂ)+u)/(↑(m:ℤ)*z+↑(1:ℤ)))/p) =
      χ p * (p:ℂ)^k * (↑(m:ℤ)*z+↑(1:ℤ))^k * series a (p*z)
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_one]
    exact dilation_gamma f hd he (NeZero.pos p) z
  have e := hg.apply g (dvd_refl (m:ℤ)) z
  have ht := dot_symm g z h e
  rw [show g 1 1 = 1 by rfl,hμ,map_one,mul_one] at ht
  exact ht

end DM
end

-- Recurrence
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n q N k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {a b : ℕ → ℂ} {C y : ℝ}

lemma at_all (f : Form N k χ a) (hp : p.Prime) (m : ℕ) :
    a p * a m = thin p a m + χ p * (p:ℂ)^(k-1) * stretch p a m := by
  cases m with
  | zero => simp [thin,stretch,f.zero]
  | succ m =>
    rw [f.at_prime hp (Nat.succ_pos _),thin,stretch]
    split <;> simp

lemma heat_hecke (f : Form N k χ a) (hp : p.Prime) (hb : Fourier b)
    (hg : Moderate k C (series b)) (hy : 0 < y) :
    a p * heat0 k a b y = heat0 k (thin p a) b y +
      χ p * (p:ℂ)^(k-1) * heat0 k (stretch p a) b y := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := (hsumm (Fourier.thin f.summ p) hb hg hy).hasSum
  have h' := (hsumm (Fourier.stretch f.summ p) hb hg hy).hasSum
  have he : a p * (∑' m, lterm a b y m) =
      ∑' m, (lterm (thin p a) b y m + χ p * (p:ℂ)^(k-1) * lterm (stretch p a) b y m) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [lterm,← mul_assoc,at_all f hp]
    ring
  unfold heat0 heat
  rw [mul_left_comm,he,(h.add (h'.mul_left (χ p * (p:ℂ)^(k-1)))).tsum_eq]
  ring

lemma quad_real (h : ψ^2 = 1) (m : ZMod q) : conj (ψ m) = ψ m := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr h m with e | e | e <;> simp [e]

lemma real_heat (a : ℕ → ℂ) (k : ℕ) (h : ψ^2 = 1) (y : ℝ) :
    conj (heat0 k a (twist a ψ) y) = heat0 k a (twist a ψ) y := by
  rw [heat0,heat,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_tsum]
  refine congrArg _ (tsum_congr fun m => ?_)
  simp only [lterm,twist,map_mul,starRingEnd_self_apply,quad_real h,← Complex.exp_conj,
    map_neg,map_natCast,map_ofNat,Complex.conj_ofReal]
  ring

lemma stretch_heat (a : ℕ → ℂ) (k p : ℕ) [NeZero p] (h : ψ^2 = 1) (y : ℝ) :
    (p:ℂ)^k * heat0 k (stretch p a) (twist a ψ) y =
      ψ p * conj (heat0 k (thin p a) (twist a ψ) (p*y)) := by
  have hs : Function.support (lterm (stretch p a) (twist a ψ) y) ⊆
      Set.range (fun m => p*m) := by
    intro m hm
    rcases em (p ∣ m) with ⟨i,hi⟩|h'
    · exact ⟨i,hi.symm⟩
    · exact False.elim (hm (by simp [lterm,stretch,h']))
  have he : ∑' m, lterm (stretch p a) (twist a ψ) y m =
      ψ p * conj (∑' m, lterm (thin p a) (twist a ψ) (↑(p*y:ℝ)) m) := by
    rw [← (mul_right_injective₀ (NeZero.ne p)).tsum_eq hs,Complex.conj_tsum,← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [lterm,twist,stretch_eq,thin,Nat.cast_mul,map_mul,starRingEnd_self_apply,quad_real h,
      ← Complex.exp_conj,map_neg,map_natCast,map_ofNat,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  rw [heat0,heat,heat0,heat,he,map_mul,map_pow,Complex.conj_ofReal,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_pow]
  ring

end DM
end

-- Adjoint
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n q N k : ℕ} [NeZero n] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ q} {a b : ℕ → ℂ} {C y : ℝ}

lemma dot_hecke (f : Form N k χ a) (hp : p.Prime) (d : p*N ∣ n)
    (ha : Regular n k C a) (hb : Regular n k C b) :
    a p * dot n k (series a) (series b) =
      dot n k (lower p (series a)) (series b) +
        χ p * (p:ℂ)^(k-1) * dot n k (raise p (series a)) (series b) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf := nice_lower f d
  have hf' := nice_raise f d
  apply tendsto_nhds_unique ((dot_limit ha.nice hb.nice).const_mul _)
  refine ((dot_limit hf hb.nice).add ((dot_limit hf' hb.nice).const_mul _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change axis _ _ _ + _ * axis _ _ _ = a p * axis n (energy k a b 0) t
  rw [lower_axis f.summ hb.summ hb.bound hf hb.nice ht,
    raise_axis f.summ hb.summ hb.bound n p ht,axis_real ha hb ht,
    mul_left_comm (a p),heat_hecke f hp hb.summ hb.bound ht]
  ring

lemma up_tends (hp : 0 < p) :
    Tendsto (fun t => (p:ℝ)*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have h := scale_tends (inv_pos.mpr (show 0 < (p:ℝ) by exact_mod_cast hp))
  simpa only [div_inv_eq_mul,mul_comm _ (p:ℝ)] using h

lemma dot_reflect (f : Form N k χ a) (hp : p.Prime) (d : p*N ∣ n) (hψ : ψ^2 = 1)
    (hb : Regular n k C (twist a ψ)) :
    (p:ℂ)^k * dot n k (raise p (series a)) (series (twist a ψ)) =
      ψ p * conj (dot n k (lower p (series a)) (series (twist a ψ))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf := nice_lower f d
  have hf' := nice_raise f d
  have h1 := (dot_limit hf hb.nice).comp (up_tends hp.pos)
  apply tendsto_nhds_unique ((dot_limit hf' hb.nice).const_mul _)
  refine ((Complex.continuous_conj.continuousAt.tendsto.comp h1).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < (p:ℝ)*t := mul_pos (by exact_mod_cast hp.pos) ht
  simp only [Function.comp_apply,lower_axis f.summ hb.summ hb.bound hf hb.nice ht',
    raise_axis f.summ hb.summ hb.bound n p (show 0 < t from ht),map_mul,map_natCast]
  rw [mul_left_comm ((p:ℂ)^k),stretch_heat a k p hψ t]
  ring

end DM
end
