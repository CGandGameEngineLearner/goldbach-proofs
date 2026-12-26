import Conjectures.Goldbach.Ogp06ModelDivisor.Ripple.Sum

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def gate (h : ℤ) (p m v : ℕ) : ℝ :=
  if (p:ℤ)*v ≡ h [ZMOD (m:ℤ)] then 1 else 0

def Single (d : ℕ) (F : ℕ → ℝ) := ∃ b, F = part plain d b

lemma gate_class (h : ℤ) (hm : 0 < m) (hc : m.Coprime p) : Single m (gate h p m) := by
  obtain ⟨y,hy⟩ := Int.mod_coprime hc.symm
  obtain ⟨b,_,hb⟩ := Int.existsUnique_equiv_nat (y*h) (show 0 < (m:ℤ) by positivity)
  have ht : (p:ℤ)*b ≡ h [ZMOD (m:ℤ)] := by
    refine (hb.mul_left _).trans ?_
    rw [← mul_assoc]
    simpa using hy.mul_right h
  refine ⟨b,funext fun v => ?_⟩
  have hu : (p:ℤ)*v ≡ h [ZMOD (m:ℤ)] ↔ v ≡ b [MOD m] := by
    have hx : (p:ℤ)*v ≡ (p:ℤ)*b [ZMOD (m:ℤ)] ↔ p*v ≡ p*b [MOD m] := by
      rw [← Int.natCast_modEq_iff,Nat.cast_mul,Nat.cast_mul]
    exact ⟨fun h₁ => Nat.ModEq.cancel_left_of_coprime hc (hx.mp (h₁.trans ht.symm)),
      fun h₁ => (hx.mpr (h₁.mul_left p)).trans ht⟩
  simp only [gate,part,select,plain,hu]

lemma gate_dvd (hp : h.natAbs < p) (hv : 0 < v) (m : ℕ) :
    gate h p m v = if m ∣ hop (-h) (p*v) then 1 else 0 := by
  have hpv : h.natAbs < p*v := hp.trans_le (Nat.le_mul_of_pos_right _ hv)
  have ht : (hop (-h) (p*v):ℤ) = (p:ℤ)*v-h := by rw [← Nat.cast_mul,hop];omega
  have hu : (p:ℤ)*v ≡ h [ZMOD (m:ℤ)] ↔ m ∣ hop (-h) (p*v) := by
    rw [Int.modEq_comm,Int.modEq_iff_dvd,← Int.natCast_dvd_natCast,ht]
  simp only [gate,hu]

lemma Single.approx (hf : Single d F) (hd : 0 < d) (M : ℕ) :
    |(∑ v ∈ Icc 1 M, F v)-M/(d:ℝ)| ≤ 2 := by
  obtain ⟨b,rfl⟩ := hf
  exact plain_partial hd b M

lemma combine_class (ha : b ≡ i [MOD m]) (hb : b ≡ j [MOD r]) :
    (part plain m i * part plain r j) = part plain (m.lcm r) b := by
  funext v
  have ht : v ≡ b [MOD m.lcm r] ↔ v ≡ i [MOD m] ∧ v ≡ j [MOD r] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
    exact and_congr ⟨fun h => h.trans ha,fun h => h.trans ha.symm⟩
      ⟨fun h => h.trans hb,fun h => h.trans hb.symm⟩
  by_cases h₁ : v ≡ i [MOD m] <;> by_cases h₂ : v ≡ j [MOD r] <;>
    simp [part,select,plain,ht,h₁,h₂]

lemma Single.combine (hf : Single m F) (hg : Single r G) :
    Single (m.lcm r) (F*G) ∨ F*G = 0 := by
  obtain ⟨i,rfl⟩ := hf
  obtain ⟨j,rfl⟩ := hg
  by_cases hh : ∃ b, b ≡ i [MOD m] ∧ b ≡ j [MOD r]
  · obtain ⟨b,hi,hj⟩ := hh
    exact Or.inl ⟨b,combine_class hi hj⟩
  right
  funext v
  by_cases h₁ : v ≡ i [MOD m]
  · have h₂ : ¬v ≡ j [MOD r] := fun h₂ => hh ⟨v,h₁,h₂⟩
    simp [part,select,h₂]
  simp [part,select,h₁]

lemma Single.mul (hf : Single m F) (hg : Single r G) (hc : m.Coprime r) :
    Single (m*r) (F*G) := by
  obtain ⟨i,rfl⟩ := hf
  obtain ⟨j,rfl⟩ := hg
  obtain ⟨b,h₁,h₂⟩ := Nat.chineseRemainder' (show i ≡ j [MOD m.gcd r] by
    rw [hc.gcd_eq_one];simp [Nat.ModEq,Nat.mod_one])
  have ht := Nat.gcd_mul_lcm m r
  rw [hc.gcd_eq_one,one_mul] at ht
  exact ⟨b,(combine_class h₁ h₂).trans (by rw [ht])⟩

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def share (m r : ℕ) : ℝ := if m.Coprime r then 0 else 1

def factor (p q m r : ℕ) : ℝ := if p = q then (m.gcd r:ℝ) else share m r

def risk (p q m r : ℕ) : ℝ := factor p q m r * (1/(m:ℝ)) * (1/(r:ℝ))

lemma gcd_one (hm : 0 < m) (r : ℕ) : (1:ℝ) ≤ m.gcd r := by
  exact_mod_cast Nat.gcd_pos_of_pos_left r hm

lemma factor_pos (p q m r : ℕ) : 0 ≤ factor p q m r := by
  unfold factor share
  split_ifs <;> positivity

lemma risk_pos (p q m r : ℕ) : 0 ≤ risk p q m r := by
  have := factor_pos p q m r
  unfold risk
  positivity

lemma overlap_zero (hm : 0 < m) (hr : 0 < r) (hd : 0 < d) (hg : ¬m.Coprime r)
    (p q M : ℕ) :
    |(0:ℝ)-M/(d:ℝ)*(1/(m:ℝ))*(1/(r:ℝ))| ≤ 2+M*risk p q m r := by
  have h₁ : (1:ℝ) ≤ factor p q m r := by
    rw [factor,share,ite_eq_right hg]
    split
    · exact gcd_one hm r
    exact le_rfl
  have h₂ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₃ : (M:ℝ)/d ≤ M*factor p q m r :=
    (div_le_self (by positivity) h₂).trans (le_mul_of_one_le_right (by positivity) h₁)
  rw [zero_sub,abs_neg,abs_of_nonneg (by positivity),risk,← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (by positivity))
    (by positivity)).trans (le_add_of_nonneg_left (by norm_num))

lemma overlap_diag (hm : 0 < m) (hr : 0 < r) (hd : 0 < d) (p M : ℕ) :
    |(M:ℝ)/(d*m.lcm r:ℕ)-M/(d:ℝ)*(1/(m:ℝ))*(1/(r:ℝ))| ≤ M*risk p p m r := by
  have hl := Nat.lcm_pos hm hr
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (m.gcd r:ℝ)*m.lcm r = (m:ℝ)*r := by exact_mod_cast Nat.gcd_mul_lcm m r
  have h₃ : (M:ℝ)/(d*m.lcm r:ℕ) = M/(d:ℝ)*(m.gcd r:ℝ)*(1/(m:ℝ))*(1/(r:ℝ)) := by
    rw [Nat.cast_mul]
    field_simp
    nlinarith only [congrArg (fun x : ℝ => (M:ℝ)*x) h₂]
  have h₄ := le_mul_of_one_le_right (show 0 ≤ (M:ℝ)/d by positivity) (gcd_one hm r)
  rw [h₃,abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₄ (by positivity)) (by positivity))),
    risk,factor,ite_eq_left rfl,← mul_assoc,← mul_assoc]
  exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_self (by positivity) h₁)
    (by positivity)) (by positivity)) (by positivity))

lemma overlap_est (hf : Single m F) (hg : Single r G) (hv : Single d V)
    (hm : 0 < m) (hr : 0 < r) (hd : 0 < d) (h₁ : d.Coprime m) (h₂ : d.Coprime r)
    (hs : p ≠ q → ¬m.Coprime r → F*G = 0) (M : ℕ) :
    |(∑ v ∈ Icc 1 M, (V*(F*G)) v)-M/(d:ℝ)*(1/(m:ℝ))*(1/(r:ℝ))| ≤ 2+M*risk p q m r := by
  by_cases hc : m.Coprime r
  · have h₃ := (hv.mul (hf.mul hg hc) (h₁.mul_right h₂)).approx (by positivity) M
    rw [show (M:ℝ)/d*(1/(m:ℝ))*(1/(r:ℝ)) = M/(d*(m*r):ℕ) by push_cast;ring]
    exact h₃.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (risk_pos _ _ _ _)))
  by_cases he : F*G = 0
  · rw [he,mul_zero]
    simpa using overlap_zero hm hr hd hc p q M
  obtain rfl : p = q := by_contra fun h => he (hs h hc)
  have h₃ := (hf.combine hg).resolve_right he
  have h₄ := h₁.mul_right h₂
  have h₅ := (hv.mul h₃ (h₄.coprime_dvd_right (Nat.lcm_dvd_mul m r))).approx
    (Nat.mul_pos hd (Nat.lcm_pos hm hr)) M
  exact (abs_sub_le _ _ _).trans (add_le_add h₅ (overlap_diag hm hr hd p M))

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

lemma single_inv (hm : 0 < m) : 1/(m:ℝ) ≤ 1 := by
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hm

lemma scaled_err {z a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : |z| ≤ 2) :
    |z*a| ≤ 2 := by
  rw [abs_mul,abs_of_nonneg ha]
  exact (mul_le_of_le_one_right (abs_nonneg _) ha').trans hz

lemma Single.scaled (hf : Single d V) (hg : Single m F) (hd : 0 < d) (hm : 0 < m)
    (hr : 0 < r) (h₁ : d.Coprime m) (M : ℕ) :
    |(∑ v ∈ Icc 1 M, (V*F) v)*(1/(r:ℝ))-M/(d:ℝ)*(1/(m:ℝ))*(1/(r:ℝ))| ≤ 2 := by
  rw [← sub_mul,show (M:ℝ)/d*(1/(m:ℝ)) = (M:ℝ)/(d*m:ℕ) by push_cast;ring]
  exact scaled_err (by positivity) (single_inv hr) ((hf.mul hg h₁).approx (by positivity) M)

lemma err_four {x y z w a t : ℝ} (hx : |x-a| ≤ 2+t) (hy : |y-a| ≤ 2)
    (hz : |z-a| ≤ 2) (hw : |w-a| ≤ 2) : |x-y-z+w| ≤ 8+t := by
  rw [abs_le] at *
  constructor <;> linarith

lemma single_cov (hf : Single m F) (hg : Single r G) (hv : Single d V ∨ V = 0)
    (hm : 0 < m) (hr : 0 < r) (hd : 0 < d) (h₁ : d.Coprime m) (h₂ : d.Coprime r)
    (hs : p ≠ q → ¬m.Coprime r → F*G = 0) (M : ℕ) :
    |∑ v ∈ Icc 1 M, V v*(F v-1/(m:ℝ))*(G v-1/(r:ℝ))| ≤ 8+M*risk p q m r := by
  rcases hv with hv|rfl
  · have h₃ := overlap_est hf hg hv hm hr hd h₁ h₂ hs M
    have h₄ := hv.scaled hf hd hm hr h₁ M
    have h₅ := hv.scaled hg hd hr hm h₂ M
    rw [mul_right_comm ((M:ℝ)/d)] at h₅
    have h₆ := scaled_err (show 0 ≤ 1/(r:ℝ) by positivity) (single_inv hr)
      (scaled_err (by positivity) (single_inv hm) (hv.approx hd M))
    rw [sub_mul,sub_mul] at h₆
    refine le_trans (le_of_eq (congrArg abs ?_)) (err_four h₃ h₄ h₅ h₆)
    simp only [sum_mul,← sum_sub_distrib,← sum_add_distrib,Pi.mul_apply]
    exact sum_congr rfl fun v hv => by ring
  have h₃ := risk_pos p q m r
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,abs_zero]
  positivity

lemma two_cov (hf : Single m F) (hg : Single r G) (ha : Single d V) (hb : Single d W)
    (hm : 0 < m) (hr : 0 < r) (hd : 0 < d) (h₁ : d.Coprime m) (h₂ : d.Coprime r)
    (hs : p ≠ q → ¬m.Coprime r → F*G = 0) (M : ℕ) :
    |∑ v ∈ Icc 1 M, (V v*(F v-1/(m:ℝ)))*(W v*(G v-1/(r:ℝ)))| ≤ 8+M*risk p q m r := by
  have ht := ha.combine hb
  rw [Nat.lcm_self] at ht
  refine le_trans (le_of_eq (congrArg abs ?_)) (single_cov hf hg ht hm hr hd h₁ h₂ hs M)
  exact sum_congr rfl fun v hv => by rw [Pi.mul_apply];ring

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def markers (H : ℕ) := band (sizeAt (1/10) H) (sizeAt (4/10) H)

lemma marker_mem : p ∈ markers H ↔ p.Prime ∧ sizeAt (1/10) H < p ∧
    (p:ℝ) ≤ sizeAt (4/10) H := arena_mem

lemma marker_big (hp : p ∈ markers H) (ht : (n:ℝ) ≤ sizeAt (1/10) H) : n < p :=
  Nat.cast_lt (α:=ℝ) |>.mp (ht.trans_lt (marker_mem.mp hp).2.1)

lemma marker_small (hl : 1 ≤ log H) (hp : p ∈ markers H) :
    (p:ℝ) ≤ sizeAt (50/100) H := (marker_mem.mp hp).2.2.trans (sizeAt_mono hl (by norm_num))

lemma marker_early (hl : 1 ≤ log H) (hp : p ∈ markers H)
    (hd : 0 < d) (ht : (d:ℝ) ≤ sizeAt (5/100) H) : d.Coprime p :=
  ((marker_mem.mp hp).1.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hd (marker_big hp (ht.trans (sizeAt_mono hl (by norm_num)))))).symm

lemma collide (h₁ : (p:ℤ)*v ≡ h [ZMOD (m:ℤ)]) (h₂ : (q:ℤ)*v ≡ h [ZMOD (r:ℤ)]) :
    m.gcd r ∣ h.natAbs*((q:ℤ)-p).natAbs := by
  have hx : (m.gcd r:ℤ) ∣ h - (p:ℤ)*v :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m r)).trans (Int.modEq_iff_dvd.mp h₁)
  have hy : (m.gcd r:ℤ) ∣ h - (q:ℤ)*v :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m r)).trans (Int.modEq_iff_dvd.mp h₂)
  rw [← Int.natAbs_mul,← Int.natCast_dvd]
  convert dvd_sub (dvd_mul_of_dvd_left hx (q:ℤ)) (dvd_mul_of_dvd_left hy (p:ℤ)) using 1
  ring

lemma gates_disjoint (hl : 1 ≤ log H) (hh : h ≠ 0) (hb : (h.natAbs:ℝ) ≤ sizeAt (1/10) H)
    (hm : m ∈ basket H) (hp : p ∈ markers H) (hq : q ∈ markers H)
    (hne : p ≠ q) (hc : ¬m.Coprime r) : gate h p m * gate h q r = 0 := by
  have ha := basket_coprime hl hm (Int.natAbs_pos.mpr hh)
    (hb.trans (sizeAt_mono hl (by norm_num)))
  have hh' : ((q:ℤ)-p).natAbs ≤ max p q := by omega
  have ht : (max p q:ℕ) ≤ (sizeAt (50/100) H:ℝ) := by
    rw [Nat.cast_max]
    exact max_le (marker_small hl hp) (marker_small hl hq)
  have ha' := basket_coprime hl hm (show 0 < ((q:ℤ)-p).natAbs by omega)
    ((Nat.cast_le.mpr hh').trans ht)
  funext v
  simp only [Pi.mul_apply,gate,Pi.zero_apply]
  split_ifs with h₁ h₂
  · have hd := (ha.mul_right ha').coprime_dvd_left (Nat.gcd_dvd_left m r)
    exact (hc (Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_one_of_dvd_one (hd.dvd_of_dvd_mul_left
        (by simpa using collide h₁ h₂))))).elim
  all_goals simp

def kernel (h : ℤ) (d p m v : ℕ) : ℝ :=
  gate h p d v * (gate h p m v-1/(m:ℝ))

lemma basket_pos (hl : 1 ≤ log H) (hm : m ∈ basket H) : 0 < m :=
  Nat.pos_of_ne_zero ((mem_basket hl).mp hm).1.ne_zero

lemma pair_cov (hl : 1 ≤ log H) (hh : h ≠ 0) (hb : (h.natAbs:ℝ) ≤ sizeAt (1/10) H)
    (hd : 0 < d) (ht : (d:ℝ) ≤ sizeAt (5/100) H)
    (hp : p ∈ markers H) (hq : q ∈ markers H) (hm : m ∈ basket H) (hr : r ∈ basket H)
    (M : ℕ) :
    |∑ v ∈ Icc 1 M, kernel h d p m v * kernel h d q r v| ≤ 8+M*risk p q m r := by
  have hd' := ht.trans (sizeAt_mono hl (show (5/100:ℝ)≤50/100 by norm_num))
  have hm' := basket_pos hl hm
  have hr' := basket_pos hl hr
  exact two_cov
    (gate_class h hm' (basket_coprime hl hm (marker_mem.mp hp).1.pos (marker_small hl hp)))
    (gate_class h hr' (basket_coprime hl hr (marker_mem.mp hq).1.pos (marker_small hl hq)))
    (gate_class h hd (marker_early hl hp hd ht)) (gate_class h hd (marker_early hl hq hd ht))
    hm' hr' hd (basket_coprime hl hm hd hd').symm (basket_coprime hl hr hd hd').symm
    (gates_disjoint hl hh hb hm hp hq) M

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

lemma inv_sum (hl : 1 ≤ log H) (hs : S ⊆ Icc 1 H) : (∑ n ∈ S, 1/(n:ℝ)) ≤ 3*log H := by
  refine (any_harmonic (B:=1) (E:=log H) zero_le_one (by linarith)
    (fun n hn => ⟨(mem_Icc.mp (hs hn)).1,single_inv (mem_Icc.mp (hs hn)).1⟩) ?_).trans
    (by linarith)
  intro a ha b hb
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp (hs ha)).1
  exact (sub_le_self _ (Real.log_nonneg ha')).trans (Real.log_le_log
    (Nat.cast_pos.mpr (mem_Icc.mp (hs hb)).1) (Nat.cast_le.mpr (mem_Icc.mp (hs hb)).2))

def piece (i m : ℕ) : ℝ := if i ∣ m then 1/(m:ℝ) else 0

lemma piece_nn (i m : ℕ) : 0 ≤ piece i m := by unfold piece;split <;> positivity

lemma inv_mul_sum (hl : 1 ≤ log H) (hs : S ⊆ Icc 1 H) (hi : 0 < i) :
    (∑ m ∈ S, piece i m) ≤ 3*log H*(1/(i:ℝ)) := by
  have ha : S.filter (i ∣ ·) ⊆ (Icc 1 H).image (i*·) := by
    intro n hn
    obtain ⟨hn,v,rfl⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hn)
    have hv := Nat.pos_of_mul_pos_left h₁
    exact mem_image.mpr ⟨v,mem_Icc.mpr ⟨hv,(Nat.le_mul_of_pos_left _ hi).trans h₂⟩,rfl⟩
  unfold piece
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)).trans ?_
  rw [sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hi hab)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (inv_sum hl (Subset.rfl)) (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun n hn => by rw [Nat.cast_mul];exact le_of_eq (by ring)

lemma aggregate (hl : 1 ≤ log H) (hs : S ⊆ Icc 1 H)
    (ht : ∀ i ∈ T, 0 < i) (hu : ∀ i ∈ T, 0 ≤ z i)
    (ha : ∀ m ∈ S, ∀ r ∈ S, factor p q m r = 0 ∨
      ∃ i ∈ T, i ∣ m ∧ i ∣ r ∧ factor p q m r ≤ z i) :
    (∑ m ∈ S, ∑ r ∈ S, risk p q m r) ≤
      (3*log H)^2 * ∑ i ∈ T, z i * (1/(i:ℝ))^2 := by
  have hd : ∀ m ∈ S, ∀ r ∈ S, risk p q m r ≤ ∑ i ∈ T, z i * (piece i m * piece i r) := by
    intro m hm r hr
    have h₁ : ∀ i ∈ T, 0 ≤ z i * (piece i m * piece i r) :=
      fun i hi => mul_nonneg (hu i hi) (mul_nonneg (piece_nn _ _) (piece_nn _ _))
    rcases ha m hm r hr with h|⟨i,hi,h₁',h₂',h₃⟩
    · rw [risk,h,zero_mul,zero_mul]
      exact sum_nonneg h₁
    refine le_trans ?_ (single_le_sum h₁ hi)
    rw [risk,piece,piece,ite_eq_left h₁',ite_eq_left h₂',← mul_assoc]
    gcongr
  refine (sum_le_sum (fun m hm => sum_le_sum (hd m hm))).trans ?_
  simp_rw [sum_comm (s:=S) (t:=T)]
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  simp only [← mul_sum,← sum_mul]
  rw [← sq]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ =>
    piece_nn _ _) (inv_mul_sum hl hs (ht i hi)) 2) (hu i hi)) ?_
  exact le_of_eq (by ring)

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def gain (H : ℕ) := 1/sizeAt (1/10) H

def weight (H p q : ℕ) := if p=q then 1 else gain H

lemma gain_pos (H : ℕ) : 0 < gain H := one_div_pos.mpr (Real.exp_pos _)

lemma weight_pos (H p q : ℕ) : 0 < weight H p q := by
  rw [weight];split
  · exact zero_lt_one
  exact gain_pos H

lemma gain_bound (hl : 1 ≤ log H) (ht : T ⊆ Icc 1 H)
    (hb : ∀ i ∈ T, sizeAt (1/10) H < (i:ℝ)) :
    (∑ i ∈ T, (1/(i:ℝ))^2) ≤ 3*log H*gain H := by
  have hg := gain_pos H
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (inv_sum hl ht) hg.le)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.exp_pos _)
    (hb i hi).le) (by positivity)

lemma diag_sum (hl : 1 ≤ log H) (hs : S ⊆ Icc 1 H) (p : ℕ) :
    (∑ m ∈ S, ∑ r ∈ S, risk p p m r) ≤ (3*log H)^3 := by
  have hl' := zero_lt_one.trans_le hl
  have ha : (∑ i ∈ Icc 1 H, (i:ℝ)*(1/(i:ℝ))^2) ≤ 3*log H := by
    refine le_trans ?_ (inv_sum hl (Subset.rfl))
    refine sum_le_sum fun i hi => ?_
    have hi' : 0 < i := (mem_Icc.mp hi).1
    exact le_of_eq (by field_simp)
  rw [pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  refine aggregate hl hs (fun _ hi => (mem_Icc.mp hi).1) (fun _ _ => Nat.cast_nonneg _)
    (fun m hm r hr => Or.inr ?_)
  obtain ⟨hm,hm'⟩ := mem_Icc.mp (hs hm)
  exact ⟨m.gcd r,mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left r hm,
    (Nat.le_of_dvd hm (Nat.gcd_dvd_left m r)).trans hm'⟩,Nat.gcd_dvd_left _ _,
    Nat.gcd_dvd_right _ _,by simp [factor]⟩

lemma risk_sum (hl : 1 ≤ log H) (hs : basket H ⊆ Icc 1 H) (ht : Spectrum.both H ⊆ primes H)
    (p q : ℕ) :
    (∑ m ∈ basket H, ∑ r ∈ basket H, risk p q m r) ≤ (3*log H)^3*weight H p q := by
  rw [weight]
  split
  next he => subst q;rw [mul_one];exact diag_sum hl hs p
  next he =>
    have h₁ : Spectrum.both H ⊆ Icc 1 H := by
      intro i hi
      have hu := (mem_primes (Nat.cast_nonneg H)).mp (ht hi)
      exact mem_Icc.mpr ⟨hu.1.pos,Nat.cast_le.mp hu.2⟩
    have h₂ := gain_bound hl h₁ fun i hi => (sizeAt_mono hl (by norm_num)).trans_lt
      (both_mem hl hi).2.1
    have h₃ : (∑ i ∈ Spectrum.both H, 1 * (1/(i:ℝ))^2) ≤ 3*log H*gain H := by
      simpa using h₂
    rw [pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
    refine aggregate hl hs (fun _ hi => (mem_Icc.mp (h₁ hi)).1) (fun _ _ => zero_le_one) ?_
    intro m hm r hr
    rw [factor,ite_eq_right he,share]
    split
    · exact Or.inl rfl
    next hc =>
      obtain ⟨i,hi,him,hir⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact Or.inr ⟨i,((mem_basket hl).mp hm).2.1 (Nat.mem_primeFactors.mpr
        ⟨hi,him,(basket_pos hl hm).ne'⟩),him,hir,le_rfl⟩

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def line (W : ℕ → ℝ) (H : ℕ) (h : ℤ) (d p v : ℕ) :=
  ∑ m ∈ basket H, W m * kernel h d p m v

def defect (H : ℕ) := (log H ^ (100:ℝ))^2 * ((basket H).card:ℝ)^2*8

def slope (H : ℕ) := (log H ^ (100:ℝ))^2 * (3*log H)^3

lemma defect_nn (H : ℕ) : 0 ≤ defect H := by unfold defect;positivity

lemma slope_nn (hl : 1 ≤ log H) : 0 ≤ slope H := by
  have := zero_lt_one.trans_le hl
  unfold slope
  positivity

lemma line_mul (W : ℕ → ℝ) (H : ℕ) (h : ℤ) (d p q M : ℕ) :
    ∑ v ∈ Icc 1 M, line W H h d p v * line W H h d q v =
    ∑ m ∈ basket H, ∑ r ∈ basket H, (W m*W r) *
      ∑ v ∈ Icc 1 M, kernel h d p m v*kernel h d q r v := by
  simp only [line,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r hr => by rw [mul_sum];exact sum_congr rfl fun _ _ => by ring

lemma line_cov (hw : Data W H) (hh : h ≠ 0) (hb : (h.natAbs:ℝ) ≤ sizeAt (1/10) H)
    (hs : basket H ⊆ Icc 1 H) (ha : Spectrum.both H ⊆ primes H)
    (hd : 0 < d) (ht : (d:ℝ) ≤ sizeAt (5/100) H)
    (hp : p ∈ markers H) (hq : q ∈ markers H) (M : ℕ) :
    |∑ v ∈ Icc 1 M, line W H h d p v * line W H h d q v| ≤
      defect H + M*slope H*weight H p q := by
  have hl := zero_lt_one.trans_le hw.hl
  rw [line_mul]
  calc
    _ ≤ ∑ m ∈ basket H, ∑ r ∈ basket H, (log H ^ (100:ℝ))^2*(8+M*risk p q m r) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_))
      rw [abs_mul,abs_of_nonneg (mul_nonneg (hw.weights.pos _) (hw.weights.pos _)),sq]
      exact mul_le_mul (mul_le_mul (basket_bd hw hm) (basket_bd hw hr) (hw.weights.pos _)
        (by positivity)) (pair_cov hw.hl hh hb hd ht hp hq hm hr M) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (risk_sum hw.hl hs ha p q) (Nat.cast_nonneg M))) (sq_nonneg _)) ?_
      exact le_of_eq (by unfold defect slope; ring)

lemma line_eq (hp : h.natAbs < p) (hv : 0 < v) (W : ℕ → ℝ) (H d : ℕ) :
    line W H h d p v = if d ∣ hop (-h) (p*v) then
      takeAt W H (hop (-h) (p*v)) - priceSum W H else 0 := by
  have hu : h.natAbs < p*v := hp.trans_le (Nat.le_mul_of_pos_right _ hv)
  have hx : hop (-h) (p*v) ≠ 0 := by unfold hop;omega
  by_cases hd : d ∣ hop (-h) (p*v)
  · have he : (hop (-h) (p*v)).divisors ∩ basket H =
        (basket H).filter (· ∣ hop (-h) (p*v)) := by ext; simp [Nat.mem_divisors,hx,and_comm]
    simp only [line,kernel,gate_dvd hp hv,ite_eq_left hd,one_mul,takeAt,he,sum_filter,
      priceSum,unionMass,← sum_sub_distrib]
    exact sum_congr rfl fun m hm => by split <;> ring
  simp [line,kernel,gate_dvd hp hv,hd]

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

lemma abel_weight (F : ℕ → ℝ) (M : ℕ) :
    ∑ v ∈ Icc 1 M, (v:ℝ)*F v =
    M*(∑ v ∈ Icc 1 M, F v) - ∑ n ∈ range M, ∑ v ∈ Icc 1 n, F v := by
  induction M with
  | zero => simp
  | succ M ih =>
    have ht : Icc 1 (M+1) = insert (M+1) (Icc 1 M) := by ext;simp;omega
    rw [ht,sum_insert (by simp),ih,sum_insert (by simp),sum_range_succ,Nat.cast_add_one]
    ring

lemma abel_bound (_ha : 0 ≤ X) (hb : 0 ≤ Y) (M : ℕ)
    (hf : ∀ n, |∑ v ∈ Icc 1 n, F v| ≤ X+n*Y) :
    |∑ v ∈ Icc 1 M, (v:ℝ)*F v| ≤ 2*M*X + 2*(M:ℝ)^2*Y := by
  rw [abel_weight]
  have ht : 0 ≤ (M:ℝ) := by positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ht]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hf M) ht)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (X+M*Y) (fun n hn =>
      (hf n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (mem_range.mp hn).le) hb)))))).trans ?_
  rw [card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

def bound (H : ℕ) (p q : ℕ) : ℝ :=
  2*H*defect H + 2*(H:ℝ)^2*slope H*(1/(p:ℝ))*(1/(q:ℝ))*weight H p q

lemma bound_nn (hl : 1 ≤ log H) (p q : ℕ) : 0 ≤ bound H p q := by
  have := defect_nn H
  have := slope_nn hl
  have := weight_pos H p q
  unfold bound
  positivity

lemma cov_bound (hw : Data W H) (hh : h ≠ 0) (hb : (h.natAbs:ℝ) ≤ sizeAt (1/10) H)
    (hs : basket H ⊆ Icc 1 H) (ha : Spectrum.both H ⊆ primes H)
    (hd : 0 < d) (ht : (d:ℝ) ≤ sizeAt (5/100) H)
    (hp : p ∈ markers H) (hq : q ∈ markers H)
    (hM : M ≤ H) (h₁ : p*M ≤ H) (h₂ : q*M ≤ H) :
    |∑ v ∈ Icc 1 M, (v:ℝ)*(line W H h d p v*line W H h d q v)| ≤ bound H p q := by
  have hx := defect_nn H
  have hy := slope_nn hw.hl
  have hw' := weight_pos H p q
  refine (abel_bound (F:=fun v => line W H h d p v*line W H h d q v)
    hx (mul_nonneg hy hw'.le) M (fun n => ?_)).trans ?_
  · rw [← mul_assoc]
    exact line_cov hw hh hb hs ha hd ht hp hq n
  have hu (i : ℕ) (hi : i ∈ markers H) (ht : i*M ≤ H) :
      (M:ℝ) ≤ H*(1/(i:ℝ)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (Nat.cast_pos.mpr (marker_mem.mp hi).1.pos),
      mul_comm]
    exact_mod_cast ht
  have hv : (M:ℝ)^2 ≤ H*(1/(p:ℝ))*(H*(1/(q:ℝ))) := by
    rw [sq]
    exact mul_le_mul (hu p hp h₁) (hu q hq h₂) (by positivity) (by positivity)
  refine add_le_add (by gcongr) (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg hy hw'.le)) ?_)
  exact le_of_eq (by ring)

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

structure Frame (W : ℕ → ℝ) (H : ℕ) (h : ℤ) : Prop extends Data W H where
  shift : h ≠ 0
  size : (h.natAbs:ℝ) ≤ sizeAt (1/10) H
  index : basket H ⊆ Icc 1 H
  body : Spectrum.both H ⊆ primes H
  small : markers H ⊆ Icc 1 H

def entry (W : ℕ → ℝ) (H : ℕ) (h : ℤ) (d Y p v : ℕ) : ℝ :=
  if p*v ≤ Y then line W H h d p v else 0

def row (s : Finset ℕ) (U : ℕ → ℕ → ℝ) (z : ℕ → ℂ) (v : ℕ) : ℂ :=
  ∑ p ∈ s, z p * (U p v:ℂ)

def gram (H : ℕ) (U : ℕ → ℕ → ℝ) (p q : ℕ) :=
  ∑ v ∈ Icc 1 H, (v:ℝ)*(U p v * U q v)

lemma gram_le (hw : Frame W H h) (hd : 0 < d) (ht : (d:ℝ) ≤ sizeAt (5/100) H)
    (hy : Y₀ ≤ H) (hp : p ∈ markers H) (hq : q ∈ markers H) :
    |gram H (entry W H h d Y₀) p q| ≤ bound H p q := by
  have hp' := (marker_mem.mp hp).1.pos
  have hq' := (marker_mem.mp hq).1.pos
  let M := min H (min (Y₀/p) (Y₀/q))
  have hm : M ≤ H ∧ p*M ≤ Y₀ ∧ q*M ≤ Y₀ := by
    rw [mul_comm p,mul_comm q,← Nat.le_div_iff_mul_le hp',← Nat.le_div_iff_mul_le hq']
    unfold M;omega
  have hi : Icc 1 M = (Icc 1 H).filter fun v => p*v ≤ Y₀ ∧ q*v ≤ Y₀ := by
    ext v
    rw [mem_filter,mem_Icc,mem_Icc,mul_comm p,mul_comm q,
      ← Nat.le_div_iff_mul_le hp',← Nat.le_div_iff_mul_le hq']
    unfold M;omega
  refine le_trans (le_of_eq (congrArg abs ?_)) (cov_bound hw.toData hw.shift hw.size
    hw.index hw.body hd ht hp hq hm.1 (hm.2.1.trans hy) (hm.2.2.trans hy))
  rw [hi,sum_filter,gram]
  exact sum_congr rfl fun v _ => by
    by_cases a : p*v ≤ Y₀ <;> by_cases b : q*v ≤ Y₀ <;> simp [entry,a,b]

lemma row_identity (H : ℕ) (U : ℕ → ℕ → ℝ) (z : ℕ → ℂ) (s : Finset ℕ) :
    ((∑ v ∈ Icc 1 H, (v:ℝ)*‖row s U z v‖^2 : ℝ):ℂ) =
      ∑ p ∈ s, ∑ q ∈ s, z p * conj (z q) * (gram H U p q : ℂ) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,row,map_sum,map_mul,Complex.conj_ofReal,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  simp only [gram,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun v hv => by ring

lemma row_norm (hw : Frame W H h) (hd : 0 < d) (ht : (d:ℝ) ≤ sizeAt (5/100) H)
    (hy : Y₀ ≤ H) (hz : ∀ n, ‖g n‖ ≤ 1) :
    (∑ v ∈ Icc 1 H, (v:ℝ)*‖row (markers H) (entry W H h d Y₀) g v‖^2) ≤
       ∑ p ∈ markers H, ∑ q ∈ markers H, bound H p q := by
  have hn : 0 ≤ ∑ v ∈ Icc 1 H, (v:ℝ)*‖row (markers H) (entry W H h d Y₀) g v‖^2 :=
    sum_nonneg fun _ _ => by positivity
  rw [← abs_of_nonneg hn,← Real.norm_eq_abs,← Complex.norm_real,row_identity]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => (norm_sum_le _ _).trans
    (sum_le_sum fun q hq => ?_))
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hz p)).trans (hz q))).trans
    (gram_le hw hd ht hy hp hq)

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

lemma weighted_avg (hw : Frame W H h) :
    (∑ p ∈ markers H, ∑ q ∈ markers H, 1/(p:ℝ)*(1/(q:ℝ))*weight H p q) ≤
      2*(3*log H)^2*gain H := by
  have hl := hw.hl
  have hl' := zero_lt_one.trans_le hl
  have hg := gain_pos H
  have hm := inv_sum hl hw.small
  have hc := gain_bound hl hw.small fun i hi => (marker_mem.mp hi).2.1
  calc
    _ ≤ ∑ p ∈ markers H, ∑ q ∈ markers H,
        ((if p=q then (1/(p:ℝ))^2 else 0) + 1/(p:ℝ)*(1/(q:ℝ))*gain H) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      rw [weight]
      split
      next he => subst q;rw [mul_one,sq];exact le_add_of_nonneg_right (by positivity)
      rw [zero_add]
    _ ≤ _ := by
      have h₀ : 0 ≤ ∑ p ∈ markers H, 1/(p:ℝ) := sum_nonneg fun _ _ => by positivity
      simp only [sum_add_distrib,sum_ite_eq,← sum_mul,← mul_sum]
      have h₁ : (∑ p ∈ markers H, if p ∈ markers H then (1/(p:ℝ))^2 else 0) ≤
          3*log H*gain H := by
        exact (sum_congr rfl (fun i hi => ite_eq_left hi)).le.trans hc
      refine (add_le_add h₁ (mul_le_mul_of_nonneg_right (mul_le_mul hm hm h₀
        (by positivity)) hg.le)).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hl]) hg.le

def ledger (H : ℕ) :=
  ((markers H).card:ℝ)^2*(2*H*defect H) + 2*(H:ℝ)^2*slope H*(2*(3*log H)^2*gain H)

lemma bound_sum (hw : Frame W H h) :
    (∑ p ∈ markers H, ∑ q ∈ markers H, bound H p q) ≤ ledger H := by
  have ht := slope_nn hw.hl
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (weighted_avg hw)
    (show 0 ≤ 2*(H:ℝ)^2*slope H by positivity)))
  simp only [bound,sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum]
  refine add_le_add (le_of_eq (by ring)) (sum_le_sum fun p _ => sum_le_sum fun q _ => ?_)
  exact le_of_eq (by ring)

def main (W : ℕ → ℝ) (H : ℕ) (h : ℤ) (d Y : ℕ) (g b : ℕ → ℂ) :=
  ∑ v ∈ Icc 1 H, b v * row (markers H) (entry W H h d Y) g v

lemma cauchy (H : ℕ) (hb : ∀ n, ‖b₁ n‖ ≤ 1) (b : ℕ → ℂ) :
    ‖∑ v ∈ Icc 1 H, b₁ v * b v‖^2 ≤
      (∑ v ∈ Icc 1 H, 1/(v:ℝ)) * ∑ v ∈ Icc 1 H, (v:ℝ)*‖b v‖^2 := by
  have hc : ‖∑ v ∈ Icc 1 H, b₁ v * b v‖ ≤ ∑ v ∈ Icc 1 H, ‖b v‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb v)
  refine (pow_le_pow_left₀ (norm_nonneg _) hc _).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
      (fun _ _ => by positivity) (fun v hv => ?_))
  have hv' : 0 < v := (mem_Icc.mp hv).1
  exact le_of_eq (by field_simp)

lemma main_sq (hw : Frame W H h) (hd : 0 < d) (ht : (d:ℝ) ≤ sizeAt (5/100) H)
    (hy : Y₀ ≤ H) (hz : ∀ n, ‖g n‖ ≤ 1) (hb : ∀ n, ‖b₁ n‖ ≤ 1) :
    ‖main W H h d Y₀ g b₁‖^2 ≤ 3*log H * ledger H := by
  have hl := zero_lt_one.trans_le hw.hl
  exact (cauchy _ hb _).trans (mul_le_mul (inv_sum hw.hl (Subset.rfl))
    ((row_norm hw hd ht hy hz).trans (bound_sum hw))
      (sum_nonneg fun _ _ => by positivity) (by positivity))

end OGP.Dispersion
end
end
