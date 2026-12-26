import Conjectures.Goldbach.Ogp06ModelDivisor.Real.Abel

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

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

def Test (G : ℕ → ℝ) (g : ℕ → ℂ) :=
  (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g (m*n) = g m*g n) ∧
  ∀ n : ℕ, 0 < n → ‖g n‖ ≤ G n

def corr (h : ℤ) (I : Finset ℕ) (b g : ℕ → ℂ) :=
  ∑ n ∈ I, b n * g (hop h n)

def sensitive (h : ℤ) (W G : ℕ → ℝ) := ∀ E : ℝ, ∃ D : ℝ, ∀ᶠ H : ℕ in atTop,
  ∀ S : Finset ℕ, S ⊆ link h H → (S.card:ℝ) ≤ rate H D →
    ∑ n ∈ S, W n * G (hop h n) ≤ rate H E

structure IndexBound (G : ℕ → ℝ) (ν : ℕ → ℕ) : Prop where
  pos : ∀ n, 0 < n → 0 < ν n
  one : ν 1 = 1
  mul : ∀ m n : ℕ, m.Coprime n → ν (m*n) = ν m * ν n
  bound : ∀ n, 0 < n → G n ≤ ν n
  thin : ∀ E : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop,
    ((spikes (fun n => (ν n:ℝ)) K H).card:ℝ) ≤ rate H E

def misses (h : ℤ) (H k : ℕ) (W G : ℕ → ℝ) :=
  ∑ n ∈ (link h H).filter (fun n => irregular H k (hop h n)), W n * G (hop h n)

structure Partner (h : ℤ) (W G : ℕ → ℝ) (r₀ : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ G n
  index : ∃ ν, IndexBound G ν
  small : ∀ J, sensitive h (prodAt (major W J)) G
  full : ∀ J, ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ A, Under A (major W J) →
    ∀ E : ℝ, excess A (primes H) ≤ E*center H →
      jointSum h H (prodAt A) G ≤ rate H (r₀+E+ε)
  missing : ∀ J k, ∀ᶠ H : ℕ in atTop, ∀ A, Under A (major W J) →
    ∀ E : ℝ, excess A (primes H) ≤ E*center H →
      misses h H k (prodAt A) G ≤ rate H (r₀+E-9/100)

lemma prod_poly (M : ℕ) (hn : 0 < n) :
    prodAt (poly M) n = ((n.divisors.card^M:ℕ):ℝ) := by
  rw [Nat.card_divisors hn.ne',Nat.cast_pow,Nat.cast_prod,← prod_pow]
  simp [prodAt,profile,poly]

lemma divisor_index (hρ : 1 ≤ ρ) (hm : ρ ≤ M) :
    IndexBound (tau ρ) (fun n => n.divisors.card ^ M) := by
  refine ⟨fun n hn => pow_pos (DeltaTransfer.d_pos hn) _,by simp,?_,?_,?_⟩
  · intro m n h
    rw [h.card_divisors_mul,mul_pow]
  · exact fun n hn => (tau_bound hρ hm n).trans_eq (prod_poly _ hn)
  intro E
  obtain ⟨K,hK,hh⟩ := (poly_tame M).large_count E
  refine ⟨K,hK,?_⟩
  filter_upwards [hh] with H ht
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans ht
  intro n hn
  obtain ⟨hn,hx⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,by rw [prod_poly M (mem_Icc.mp hn).1];exact hx⟩

theorem divisor_partner (f : Form N k χ a) (hh : h ≠ 0) (hρ : 1 ≤ ρ) :
    Partner h (wt k a) (tau ρ) (ρ-1) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ρ
  refine ⟨fun n => zero_le_one.trans (tau_ge hρ n),⟨_,divisor_index hρ hM.le⟩,?_,
    fun J _ he => full_charge hh (major_tame f J) hρ he,
    fun J i => atyp_bound hh (major_tame f J) hρ i⟩
  intro J E
  obtain ⟨D,hD⟩ := (major_tame f J).light M E
  refine ⟨D,?_⟩
  filter_upwards [hD] with H ht S hs hS
  refine le_trans (sum_le_sum fun n _ => ?_) (ht h S hs hS)
  exact mul_le_mul_of_nonneg_left (tau_bound hρ hM.le _)
    (zero_le_one.trans ((major_tame f J).one_le n))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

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

lemma corr_shift (hi : I ⊆ link h H) (b g : ℕ → ℂ) :
    corr h I b g = ∑ m ∈ I.image (hop h), g m * shifted b (-h) m := by
  rw [sum_image ((link_inj h H).mono hi)]
  exact sum_congr rfl fun n hn => by
    change _ = g (hop h n)*b (hop (-h) (hop h n))
    rw [link_symm (hi hn),mul_comm]

lemma corr_filter (hi : I ⊆ link h H) (P : ℕ → Prop) (b g : ℕ → ℂ) :
    corr h (I.filter (fun n => P (hop h n))) b g =
    ∑ m ∈ (I.image (hop h)).filter P, g m * shifted b (-h) m := by
  rw [corr_shift ((filter_subset _ _).trans hi),filter_image]

lemma corr_split (h : ℤ) (I : Finset ℕ) (b g : ℕ → ℂ) (P : ℕ → Prop) :
    corr h I b g = corr h (I.filter P) b g + corr h (I.filter fun n => ¬P n) b g :=
  (sum_filter_add_sum_filter_not _ _ _).symm

lemma corr_nn (hg : Test G g) (hi : I ⊆ link h H) (hb : ∀ n ∈ I, ‖b₁ n‖ ≤ W n) :
    ‖corr h I b₁ g‖ ≤ ∑ n ∈ I, W n * G (hop h n) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul]
  exact mul_le_mul (hb n hn) (hg.2 _ (link_mem.mp (hi hn)).2.1) (norm_nonneg _)
    ((norm_nonneg _).trans (hb _ hn))

lemma corr_sub (h : ℤ) (I : Finset ℕ) (b₁ b₂ g : ℕ → ℂ) :
    corr h I (fun n => b₁ n - b₂ n) g = corr h I b₁ g - corr h I b₂ g := by
  simp only [corr,sub_mul,sum_sub_distrib]

lemma corr_smul (h : ℤ) (I : Finset ℕ) (b g : ℕ → ℂ) (c : ℝ) :
    corr h I (fun n => (c:ℂ) * b n) g = c * corr h I b g := by
  simp only [corr,mul_assoc,mul_sum]

lemma corr_congr (h : ℤ) (I : Finset ℕ) (g : ℕ → ℂ) (he : ∀ n ∈ I,b₁ n = b₂ n) :
    corr h I b₁ g = corr h I b₂ g := sum_congr rfl fun n hn => by rw [he n hn]

lemma corr_flip (h : ℤ) (x : ℕ) :
    (indices h x).image (hop h) = indices (-h) (hop h x) := by
  ext m
  simp only [mem_image,indices,mem_filter,mem_Icc,hop]
  constructor
  · rintro ⟨n,⟨⟨hn,hx⟩,hu⟩,rfl⟩
    omega
  rintro ⟨⟨hm,hu⟩,hx⟩
  exact ⟨((m:ℤ)-h).toNat,by omega⟩

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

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

lemma poly_le_major (hw : Weight W) (J n : ℕ) : prodAt (poly J) n ≤ prodAt (major W J) n := by
  unfold prodAt profile
  refine prod_le_prod₀ (fun p _ => (poly_pos J p (n.factorization p)).le) fun p _ => ?_
  refine le_mul_of_one_le_right (poly_pos _ _ _).le ?_
  exact le_trans (le_of_eq (by rw [pow_zero,hw.one] : (1:ℝ) = W (p^0)))
    (single_le_sum (f:=fun i => W (p^i)) (fun _ _ => hw.pos _) (mem_range.mpr (Nat.succ_pos _)))

lemma card_le_major (hw : Weight W) (hn : 0 < n) :
    (n.divisors.card:ℝ) ≤ prodAt (major W 1) n := by
  have hh := poly_le_major hw 1 n
  rwa [prod_poly _ hn,pow_one] at hh

lemma unit_conv (hw : Weight W) (h₁ : ∀ n, ‖b₁ n‖ ≤ 1) (h₂ : ∀ n, ‖b₂ n‖ ≤ 1) (hn : 0 < n) :
    ‖convSum b₁ b₂ n‖ ≤ prodAt (major W 1) n := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro m _
    rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) (h₂ _)).trans (h₁ m)
  rw [nsmul_eq_mul,mul_one];exact card_le_major hw hn

def trail (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) (n : ℕ) :=
  if ⌊(H:ℝ)^(1/2:ℝ)⌋₊ < n ∧ n ≤ H then longPart W H C S (Spectrum.both H) n else 0

def action (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) (σ : Finset Mode) :=
  convSum (residual W H σ) (fun n => (trail W H C S n:ℂ))

def bill (C : ℝ) := 110+(C+C+1+1)

lemma action_eq (hl : 0 < log H) (he : Z₀.value = Spectrum.raw W H σ) (C : ℝ) (S : Finset ℕ) :
    action W H C S σ = fun n => ((log H ^ (bill C):ℝ):ℂ) *
      convSum Z₀.value (Double.longWave W H C S (Spectrum.both H)) n := by
  have hs : (Spectrum.scale H:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold Spectrum.scale;positivity)
  have ht : ((log H ^ (C+C+1+1):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  funext n
  rw [action,convSum,convSum,mul_sum,he,bill,Real.rpow_add hl,Complex.ofReal_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [Spectrum.raw,trail,Double.longWave,Double.late]
  split
  · rw [Complex.ofReal_div]
    unfold Spectrum.scale at hs ⊢
    rw [mul_mul_mul_comm, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ ht]
  simp

def regularSet (h : ℤ) (H k x : ℕ) :=
  (indices h x).filter fun n => ASingle.Typical poolParam H k (hop h n)

lemma regular_image (h : ℤ) (H k x : ℕ) :
    (regularSet h H k x).image (hop h) =
      (indices (-h) (hop h x)).filter (ASingle.Typical poolParam H k) := by
  rw [← corr_flip,filter_image,regularSet]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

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

/- The divisor-count character filter of DeltaTransfer, with any integer envelope. -/
lemma index_fibre (hν : IndexBound G ν) {s : Finset ℕ} {g : ℕ → ℂ} {R : ℝ}
    (hc : Cancellation s g R)
    (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (h1 : u 1 = 1)
    (hm : ∀ a b : ℕ, a.Coprime b → u (a*b) = u a * u b)
    {j : ℕ} (hj : 0 < j) :
    ‖∑ n ∈ s.filter (fun n => ν n = j), u n * g n‖ ≤ R := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (s.sup ν + j + 1)
  have : NeZero q := ⟨hp.ne_zero⟩
  have hjq : j < q := by omega
  have hunit := (ZMod.isUnit_iff_coprime j q).mpr
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hjq)).symm
  let v (χ : DirichletCharacter ℂ q) (n : ℕ) := u n * χ (ν n : ZMod q)
  have hv (χ : DirichletCharacter ℂ q) : ‖∑ n ∈ s, v χ n * g n‖ ≤ R := by
    apply hc
    · intro n
      unfold v
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu n)).trans (χ.norm_le_one _)
    · simp [v,h1,hν.one]
    · intro a b hab
      unfold v
      rw [hm a b hab, hν.mul a b hab, Nat.cast_mul, map_mul]
      ring
  have hsum : (q.totient : ℂ) * (∑ n ∈ s.filter (fun n => ν n = j), u n * g n) =
      ∑ χ : DirichletCharacter ℂ q, χ (j : ZMod q)⁻¹ * ∑ n ∈ s, v χ n * g n := by
    simp only [sum_filter, Finset.mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun n hn => ?_
    have hl : ν n ≤ s.sup ν := le_sup hn
    have hnq : ν n < q := by omega
    have he : (j : ZMod q) = (ν n : ZMod q) ↔ ν n = j := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hjq, Nat.mod_eq_of_lt hnq, eq_comm]
    simp only [show ∀ χ : DirichletCharacter ℂ q, χ (j : ZMod q)⁻¹ * (v χ n * g n) =
      χ (j : ZMod q)⁻¹ * χ (ν n : ZMod q) * (u n * g n) from fun χ => by unfold v; ring,
      ← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit, he]
    split <;> simp
  have hpos : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← Complex.norm_natCast, ← norm_mul, hsum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => R) ?_).trans_eq (by simp [hcard])
  intro χ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hv χ)


def normalized (ν : ℕ → ℕ) (g : ℕ → ℂ) (n : ℕ) :=
  if 0 < n then g n / (ν n:ℂ) else 0

lemma normalized_bound (hν : IndexBound G ν) (hg : Test G g) (n : ℕ) :
    ‖normalized ν g n‖ ≤ 1 := by
  rw [normalized];split
  next hn =>
    rw [norm_div,Complex.norm_natCast]
    exact div_le_one_of_le₀ ((hg.2 n hn).trans (hν.bound n hn)) (by positivity)
  simp

lemma normalized_mul (hν : IndexBound G ν) (hg : Test G g) (hc : m.Coprime n) :
    normalized ν g (m*n) = normalized ν g m * normalized ν g n := by
  rcases m.eq_zero_or_pos with hm|hm
  · simp [normalized,hm]
  rcases n.eq_zero_or_pos with hn|hn
  · simp [normalized,hn]
  simp only [normalized,ite_eq_left (Nat.mul_pos hm hn),ite_eq_left hm,ite_eq_left hn,
    hν.mul m n hc,Nat.cast_mul,hg.1 m n hm hn hc,div_mul_div_comm]

lemma Test.or_zero (hg : Test G g) : g 1 = 1 ∨ ∀ n, 0 < n → g n = 0 := by
  by_cases h : g 1 = 1
  · exact .inl h
  refine .inr fun n hn => ?_
  have hx := hg.1 1 n one_pos hn (Nat.coprime_one_left _)
  rw [one_mul] at hx
  by_contra hh
  exact h (mul_right_cancel₀ hh (hx.symm.trans (one_mul _).symm))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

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

lemma index_value (hν : IndexBound G ν) (hg : Test G g) (h₁ : g 1 = 1)
    (hc : Cancellation I b₁ R) (hi : ∀ n ∈ I, 0 < n) (hj : 0 < j) :
    ‖∑ n ∈ I with ν n = j, g n * b₁ n‖ ≤ j*R := by
  have hu : normalized ν g 1 = 1 := by simp [normalized,hν.one,h₁]
  have hf := index_fibre hν hc _ (normalized_bound hν hg) hu
    (fun _ _ => normalized_mul hν hg) hj
  have he : (∑ n ∈ I with ν n = j, g n * b₁ n) =
      (j:ℂ) * ∑ n ∈ I with ν n = j, normalized ν g n * b₁ n := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn,hx⟩ := mem_filter.mp hn
    rw [normalized,ite_eq_left (hi _ hn),hx,← mul_assoc,mul_div_cancel₀ _ (show (j:ℂ) ≠ 0 by exact_mod_cast hj.ne')]
  rw [he,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

lemma index_low (hν : IndexBound G ν) (hg : Test G g)
    (hc : Cancellation I b₁ R) (hi : ∀ n ∈ I, 0 < n) (hr : 0 ≤ R) (hk : 0 ≤ K) :
    ‖∑ n ∈ I with (ν n:ℝ) ≤ K, g n * b₁ n‖ ≤ K^2*R := by
  rcases hg.or_zero with h₁|hz
  · have hm : ∀ n ∈ I.filter (fun n => (ν n:ℝ) ≤ K), ν n ∈ Icc 1 ⌊K⌋₊ :=
      fun n hn => mem_Icc.mpr ⟨hν.pos n (hi n (mem_filter.mp hn).1),
        Nat.le_floor (mem_filter.mp hn).2⟩
    rw [← sum_fiberwise_of_maps_to hm]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (K*R) ?_).trans ?_)
    · intro j hj
      obtain ⟨hj,hK⟩ := mem_Icc.mp hj
      have ht := (Nat.cast_le.mpr hK).trans (Nat.floor_le hk)
      have he : (I.filter (fun n => (ν n:ℝ) ≤ K)).filter (fun n => ν n=j) =
          I.filter (fun n => ν n=j) := by
        ext n; simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2];exact ht⟩,h.2⟩⟩
      rw [he]
      exact (index_value hν hg h₁ hc hi hj).trans (mul_le_mul_of_nonneg_right ht hr)
    rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le hk) (by positivity)
  rw [sum_eq_zero (fun n hn => by rw [hz _ (hi n (mem_filter.mp hn).1),zero_mul]),norm_zero]
  positivity

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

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

def lossAt (H b : ℕ) := 2*((H:ℝ)/(log H)^b)

lemma lossAt_eq (hl : 0 < log H) (b : ℕ) :
    lossAt H b = 2*rate H (-(b:ℝ)) := by
  rw [lossAt,rate,Real.rpow_neg hl.le,Real.rpow_natCast,div_eq_mul_inv]

lemma lossAt_nn (H b : ℕ) : 0 ≤ lossAt H b := by unfold lossAt;have := log_nn H;positivity

lemma index_high (hν : IndexBound G ν) (hs : sensitive h W G) (E C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ I : Finset ℕ, I ⊆ link h H →
      ∀ b₁ : ℕ → ℂ, (∀ n ∈ I, ‖b₁ n‖ ≤ log H ^ C * W n) → ∀ g, Test G g →
      ‖corr h (I.filter (fun n => ¬ (ν (hop h n):ℝ) ≤ log H ^ K)) b₁ g‖ ≤ rate H E := by
  obtain ⟨D,hD⟩ := hs (E-C)
  obtain ⟨K,hK,hh⟩ := hν.thin D
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,hD,logs.eventually_gt_atTop 0] with H ht hd hl I hi b₁ hb g hg
  let S := I.filter (fun n => ¬ (ν (hop h n):ℝ) ≤ log H ^ K)
  have hu : S ⊆ link h H := (filter_subset _ _).trans hi
  have hc : (S.card:ℝ) ≤ rate H D := by
    refine (Nat.cast_le.mpr (card_le_card_of_injOn (hop h) ?_
      ((link_inj h H).mono hu))).trans ht
    exact fun n hn => mem_filter.mpr ⟨link_right (hu hn),lt_of_not_ge (mem_filter.mp hn).2⟩
  refine (corr_nn hg hu (fun n hn => hb _ (mem_filter.mp hn).1)).trans ?_
  simp only [mul_assoc,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hd S hu hc) (by positivity)).trans_eq ?_
  rw [mul_comm,rate_mul hl,sub_add_cancel]

lemma Partner.lift (hp : Partner h W G r₀) (J : ℕ) (C E : ℝ) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ H : ℕ in atTop, ∀ I : Finset ℕ, I ⊆ link h H →
      ∀ b₁ : ℕ → ℂ, (∀ n ∈ I, ‖b₁ n‖ ≤ log H ^ C * prodAt (major W J) n) →
      Cancellation (I.image (hop h)) (shifted b₁ (-h)) (lossAt H b) →
      ∀ g, Test G g → ‖corr h I b₁ g‖ ≤ rate H E := by
  obtain ⟨ν,hν⟩ := hp.index
  obtain ⟨K,hK,hh⟩ := index_high hν (hp.small J) (E-1) C
  obtain ⟨b,hb⟩ := exists_nat_gt (max 0 (2*K+1-E))
  have hb' := (le_max_right _ _).trans_lt hb
  refine ⟨b,Nat.cast_pos.mp ((le_max_left _ _).trans_lt hb),?_⟩
  filter_upwards [hh,logs.eventually_ge_atTop 1,rate_compare 3 (show E-1<E by linarith)]
    with H hh hl ht I hi b₁ hw hc g hg
  have ht' := zero_lt_one.trans_le hl
  have hu := index_low hν hg hc (fun _ hn => (mem_Icc.mp (link_image hi hn)).1)
    (lossAt_nn _ _) (show 0 ≤ log H ^ K by positivity)
  rw [corr_split _ _ _ _ (fun n => (ν (hop h n):ℝ) ≤ log H ^ K),corr_filter hi
    (fun m => (ν m:ℝ) ≤ log H ^ K)]
  refine (norm_add_le _ _).trans ((add_le_add hu (hh I hi b₁ hw g hg)).trans (le_trans ?_ ht))
  rw [lossAt_eq ht',mul_left_comm,mul_comm ((log H ^ K)^2),rate_mul_nat ht']
  have hx := rate_mono hl (show -(b:ℝ)+K*↑(2:ℕ) ≤ E-1 by push_cast;linarith only [hb'])
  linarith only [hx]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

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

structure Limits (h : ℤ) (H x : ℕ) : Prop where
  room : 8*(1+x+h.natAbs) < H
  divides : h.natAbs ∣ H
  small : (h.natAbs:ℝ) ≤ log H

lemma Limits.sub (hx : Limits h H x₀) : indices h x₀ ⊆ link h H :=
  link_sub (by have := hx.room;omega)

lemma Limits.regular (hx : Limits h H x₀) (i : ℕ) : regularSet h H i x₀ ⊆ link h H :=
  (filter_subset _ _).trans hx.sub

lemma Limits.exchange (hx : Limits h H x₀) : 4*(1+hop h x₀+(-h).natAbs) < H := by
  have := hx.room
  rw [Int.natAbs_neg,hop]
  omega

lemma scale_corr (hl : 0 < log H) (he : Z₀.value = Spectrum.raw W H σ)
    (hc : ‖corr h I (convSum Z₀.value (Double.longWave W H C S (Spectrum.both H))) g‖ ≤
      rate H (E-bill C)) : ‖corr h I (action W H C S σ) g‖ ≤ rate H E := by
  rw [action_eq hl he,corr_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ log H ^ bill C by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
    (by rw [rate_mul hl,sub_add_cancel])

theorem bilinear (f : Form N k χ a) (hn : ¬ CM a) (hh : h ≠ 0)
    (hp : Partner h (wt k a) G r₀) (hc : 1 ≤ C) (E : ℝ) :
    ∃ k₁ k₂ p : ℕ, ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H, (log H ^ (p:ℝ))^3 ≤ w →
      w ≤ sizeAt (95/100) H → Cut H (primes w) (Spectrum.both H) →
      ∀ x : ℕ, Limits h H x →
      ∃ (i : ℕ) (σ : Finset Mode), (i = k₁ ∨ i = k₂) ∧
        Projected (wt k a) H (p:ℝ) (Spectrum.precision p) σ ∧ ∀ g, Test G g →
        ‖corr h (regularSet h H i x) (action (wt k a) H C (primes w) σ) g‖ ≤ rate H E := by
  obtain ⟨b,hb,hlift⟩ := hp.lift 1 0 (E-bill C)
  obtain ⟨k₁,k₂,hh'⟩ := Double.paired f hn hc threshold_nn hb
  obtain ⟨p,ht⟩ := hh'.exists
  refine ⟨k₁,k₂,p,?_⟩
  filter_upwards [ht,short_column f p,Double.supply f hn hc Spectrum.threshold p,
    hlift,logs.eventually_gt_atTop 0] with H hT hs hD hu hl w hw hw' hw'' hcut x hx
  obtain ⟨σ,Z,hs,he,hZ⟩ := hs
  have hd := hD w hw hw' hw'' _ hcut
  obtain ⟨i,hi,hc'⟩ := hT w hw hw' hw'' _ hcut _ (-h) (neg_ne_zero.mpr hh) hx.exchange
    (by rw [Int.natAbs_neg];exact hx.divides) (by rw [Int.natAbs_neg];exact hx.small) Z hZ
  refine ⟨i,σ,hi,hs,fun g hg => scale_corr hl he (hu _ (hx.regular i) _ ?_ ?_ g hg)⟩
  · intro n hn
    rw [Real.rpow_zero,one_mul]
    exact unit_conv f.weights Z.bound hd.2 (link_mem.mp (hx.regular i hn)).1.1
  rw [regular_image]
  exact hc'

end OGP.Model
end
end
