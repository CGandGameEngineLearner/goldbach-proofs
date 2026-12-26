import Conjectures.Goldbach.Ogp06ModelDivisor.Sieve.Cutoff

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

def residue (e : ℕ) (h : ℤ) := ((-h) % e).toNat

lemma residue_ok (he : 0 < e) (h : ℤ) : (residue e h : ℤ) ≡ -h [ZMOD (e:ℤ)] := by
  rw [residue,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (e:ℤ) ≠ 0))]
  exact Int.mod_modEq _ _

lemma cast_dvd_shift (d : ℕ) (h : ℤ) : (d:ℤ) ∣ h ↔ d ∣ h.natAbs := by
  rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs]

lemma residue_hop (he : 0 < e) (hn : n ∈ link h H) :
    e ∣ hop h n ↔ n ≡ residue e h [MOD e] := by
  rw [← Int.natCast_dvd_natCast,link_eq hn,← Int.natCast_modEq_iff]
  have hh := residue_ok he h
  rw [show (n:ℤ) ≡ residue e h [ZMOD (e:ℤ)] ↔ (n:ℤ) ≡ -h [ZMOD (e:ℤ)] from
    ⟨fun u => u.trans hh,fun u => u.trans hh.symm⟩,Int.modEq_iff_dvd,
    show -h-(n:ℤ) = -(n+h) by ring,dvd_neg]

lemma residue_gcd (he : 0 < e) (d : ℕ) (h : ℤ) :
    0 ≡ residue e h [MOD d.gcd e] ↔ d.gcd e ∣ h.natAbs := by
  have ht := (residue_ok he h).of_dvd ((Int.natCast_dvd_natCast).mpr (Nat.gcd_dvd_right d e))
  rw [← Int.natCast_modEq_iff,Nat.cast_zero,← cast_dvd_shift]
  rw [show (0:ℤ) ≡ residue e h [ZMOD (d.gcd e:ℤ)] ↔ (0:ℤ) ≡ -h [ZMOD (d.gcd e:ℤ)] from
    ⟨fun u => u.trans ht,fun u => u.trans ht.symm⟩,Int.modEq_iff_dvd,sub_zero,dvd_neg]

lemma joint_soluble (hn : n ∈ link h H) (hl : d ∣ n) (hr : e ∣ hop h n) :
    d.gcd e ∣ h.natAbs := by
  have h₁ := Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left d e).trans hl)
  have h₂ := Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_right d e).trans hr)
  rw [link_eq hn] at h₂
  exact (cast_dvd_shift _ _).mp ((dvd_add_right h₁).mp h₂)

lemma joint_class (he : 0 < e) (hg : d.gcd e ∣ h.natAbs) (H : ℕ) :
    ∃ b : ℕ, ∀ n ∈ link h H, d ∣ n ∧ e ∣ hop h n ↔ n ≡ b [MOD d.lcm e] := by
  obtain ⟨b,h₁,h₂⟩ := Nat.chineseRemainder' ((residue_gcd he d h).mpr hg)
  refine ⟨b,fun n hn => ?_⟩
  rw [residue_hop he hn,← Nat.modEq_zero_iff_dvd,← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact and_congr ⟨fun u => u.trans h₁.symm,fun u => u.trans h₁⟩
    ⟨fun u => u.trans h₂.symm,fun u => u.trans h₂⟩

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

def coincidence (h : ℤ) (d e : ℕ) : ℝ :=
  if d.gcd e ∣ h.natAbs then 1/(d.lcm e:ℝ) else 0

def occur (h : ℤ) (H d e : ℕ) := (link h H).filter fun n => d ∣ n ∧ e ∣ hop h n

lemma link_interval (h : ℤ) (H : ℕ) : link h H = Icc (1+(-h).toNat) (H-h.toNat) := by
  ext n
  rw [link_mem,mem_Icc]
  unfold hop
  omega

lemma link_complement (h : ℤ) (H : ℕ) : ((Icc 1 H) \ link h H).card ≤ h.natAbs := by
  rw [card_sdiff_of_subset (link_left h H),link_interval,Nat.card_Icc,Nat.card_Icc]
  omega

lemma link_partial (h : ℤ) (H : ℕ) (hd : 0 < d) (b : ℕ) :
    |(∑ j ∈ link h H, part plain d b j) - H/(d:ℝ)| ≤ h.natAbs+2 := by
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (plain_partial hd b H))
  rw [abs_sub_comm,← sum_sdiff_eq_sub (link_left h H),
    abs_of_nonneg (sum_nonneg fun _ _ => plain_pos _ _ _)]
  refine (sum_le_card_nsmul _ _ 1 (fun _ _ => select_le _ _ _ zero_le_one)).trans ?_
  rw [nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (link_complement h H)

lemma occur_est (h : ℤ) (H : ℕ) (hd : 0 < d) (he : 0 < e) :
    |((occur h H d e).card:ℝ) - H * coincidence h d e| ≤ h.natAbs+2 := by
  rw [coincidence]
  split
  next hg =>
    obtain ⟨b,hb⟩ := joint_class he hg H
    have hh : ((occur h H d e).card:ℝ) =
        ∑ n ∈ link h H, part plain (d.lcm e) b n := by
      rw [← mul_one ((occur h H d e).card:ℝ),← nsmul_eq_mul,← sum_const,occur,sum_filter]
      refine sum_congr rfl fun n hn => ?_
      by_cases hi : n ≡ b [MOD d.lcm e] <;> simp [part,select,plain,hb n hn,hi]
    rw [hh,← mul_div_assoc,mul_one]
    exact link_partial h H (Nat.lcm_pos hd he) b
  next hg =>
    have he : occur h H d e = ∅ := eq_empty_of_forall_notMem fun n hn =>
      hg (joint_soluble (mem_filter.mp hn).1 (mem_filter.mp hn).2.1 (mem_filter.mp hn).2.2)
    rw [he,card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
    positivity

lemma coin_nn (h : ℤ) (d e : ℕ) : 0 ≤ coincidence h d e := by unfold coincidence;split <;> positivity

lemma coin_le (hh : h ≠ 0) (hd : 0 < d) (he : 0 < e) :
    coincidence h d e ≤ h.natAbs / ((d:ℝ)*e) := by
  rw [coincidence]
  split
  next hg =>
    have hg' := Nat.le_of_dvd (Int.natAbs_pos.mpr hh) hg
    have hl := Nat.lcm_pos hd he
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← Nat.cast_mul,
      ← Nat.gcd_mul_lcm,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg') (by positivity)
  positivity

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

lemma smooth.sub_dvd (h : smooth S n) (h₁ : 0 < d) (h₂ : d ∣ n) : smooth S d := by
  refine ⟨h₁,fun p hp => h.2 (Nat.mem_primeFactors.mpr ?_)⟩
  obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨hp,hp'.trans h₂,h.1.ne'⟩

lemma smooth.mul (hd : smooth S d) (he : smooth S e) : smooth S (d*e) := by
  refine ⟨Nat.mul_pos hd.1 he.1,fun p hp => ?_⟩
  obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
  exact (hp.dvd_mul.mp hp').elim
    (fun h => hd.2 (Nat.mem_primeFactors.mpr ⟨hp,h,hd.1.ne'⟩))
    (fun h => he.2 (Nat.mem_primeFactors.mpr ⟨hp,h,he.1.ne'⟩))

lemma smooth.gcd (hd : smooth S d) (he : smooth S e) : smooth S (d.gcd e) :=
  hd.sub_dvd (Nat.gcd_pos_of_pos_left e hd.1) (Nat.gcd_dvd_left _ _)

lemma smooth.lcm (hd : smooth S d) (he : smooth S e) : smooth S (d.lcm e) :=
  (hd.mul he).sub_dvd (Nat.lcm_pos hd.1 he.1) (Nat.lcm_dvd_mul _ _)

lemma gcd_val (hd : 0 < d) (he : 0 < e) (p : ℕ) :
    (d.gcd e).factorization p = min (d.factorization p) (e.factorization p) := by
  rw [Nat.factorization_gcd hd.ne' he.ne']
  rfl

lemma lcm_val (hd : 0 < d) (he : 0 < e) (p : ℕ) :
    (d.lcm e).factorization p = max (d.factorization p) (e.factorization p) := by
  rw [Nat.factorization_lcm hd.ne' he.ne']
  rfl

def cell (h : ℤ) (p i j : ℕ) : ℝ :=
  if p^(min i j) ∣ h.natAbs then 1/(p:ℝ)^(max i j) else 0

lemma coincidence_prod (hh : h ≠ 0) (hs : PrimeSet S) (hd : smooth S d) (he : smooth S e) :
    coincidence h d e =
      ∏ p ∈ S, cell h p (d.factorization p) (e.factorization p) := by
  have hg := hd.gcd he
  have hl := hd.lcm he
  rw [coincidence]
  split
  next ht =>
    have hx (p : ℕ) (hp : p ∈ S) :
        cell h p (d.factorization p) (e.factorization p) =
          1/(p:ℝ)^((d.lcm e).factorization p) := by
      rw [cell,← gcd_val hd.1 he.1,← lcm_val hd.1 he.1,
        ite_eq_left ((Nat.ordProj_dvd _ p).trans ht)]
    rw [prod_congr rfl hx,prod_div_distrib,prod_const_one]
    congr 2
    exact_mod_cast (small_eq hl).symm
  next ht =>
    rw [hg.le (Int.natAbs_pos.mpr hh)] at ht
    push Not at ht
    obtain ⟨p,hp,hp'⟩ := ht
    symm
    refine prod_eq_zero hp ?_
    rw [cell,← gcd_val hd.1 he.1,ite_eq_right]
    exact fun h' => hp'.not_ge (((hs p hp).pow_dvd_iff_le_factorization
      (Int.natAbs_pos.mpr hh).ne').mp h')

lemma cell_le (hh : h ≠ 0) (hp : p.Prime) (i j : ℕ) :
    cell h p i j ≤ h.natAbs/((p:ℝ)^i*p^j) := by
  have hp' := hp.pos
  rw [cell]
  split
  next h₁ =>
    have h₂ : (p:ℝ)^(min i j) ≤ h.natAbs := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hh) h₁
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add,
      ← min_add_max i j,pow_add]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  positivity

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

lemma euler_double {α : Type*} [CommSemiring α] (hs : PrimeSet S)
    (F : ℕ → ℕ → ℕ → α) (s t : ℕ → Finset ℕ) :
    (∑ d ∈ numbers S s, ∑ e ∈ numbers S t,
      ∏ p ∈ S, F p (d.factorization p) (e.factorization p)) =
    ∏ p ∈ S, ∑ i ∈ s p, ∑ j ∈ t p, F p i j := by
  refine Eq.trans ?_ (euler hs (fun p i => ∑ j ∈ t p, F p i j) s)
  exact sum_congr rfl fun d _ => euler hs (fun p j => F p (d.factorization p) j) t

def jointTerm (h : ℤ) (S : Finset ℕ) (A B : ℕ → ℕ → ℝ) (d e : ℕ) :=
  profile S (difference A) d * profile S (difference B) e * coincidence h d e

def jointLocal (h : ℤ) (A B : ℕ → ℕ → ℝ) (p i j : ℕ) :=
  difference A p i * difference B p j * cell h p i j

def primeMean (h : ℤ) (A B : ℕ → ℕ → ℝ) (m p : ℕ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, jointLocal h A B p i j

def rectangle (S : Finset ℕ) (m : ℕ) := numbers S (fun _ => range m)

def jointMean (h : ℤ) (S : Finset ℕ) (A B : ℕ → ℕ → ℝ) (T : Finset ℕ) :=
  ∑ d ∈ T, ∑ e ∈ T, jointTerm h S A B d e

lemma rect_smooth (hs : PrimeSet S) (hd : d ∈ rectangle S m) : smooth S d :=
  ((mem_numbers hs).mp hd).1

lemma joint_prod (hh : h ≠ 0) (hs : PrimeSet S) (m : ℕ) (A B : ℕ → ℕ → ℝ) :
    jointMean h S A B (rectangle S m) = ∏ p ∈ S, primeMean h A B m p := by
  refine Eq.trans ?_ (euler_double hs (jointLocal h A B) (fun _ => range m) (fun _ => range m))
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  rw [jointTerm,coincidence_prod hh hs (rect_smooth hs hd) (rect_smooth hs he)]
  simp only [jointLocal,profile,prod_mul_distrib]

lemma short_rect (hs : PrimeSet S) (hr : 0 ≤ R) (hm : R ≤ (m:ℝ)) :
    short S R ⊆ rectangle S m := by
  intro d hd
  obtain ⟨hd,hR⟩ := (short_mem hr).mp hd
  exact (mem_numbers hs).mpr ⟨hd,fun p _ => mem_range.mpr
    ((Nat.factorization_lt p hd.1.ne').trans_le (Nat.cast_le.mp (hR.trans hm)))⟩

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

def edge (A : ℕ → ℕ → ℝ) (m p : ℕ) := ∑ i ∈ range m, difference A p i / (p:ℝ)^i

lemma cell_axial (h : ℤ) (p j : ℕ) :
    cell h p 0 j = 1/(p:ℝ)^j ∧ cell h p j 0 = 1/(p:ℝ)^j := by
  simp [cell]

lemma cell_skip (hh : ¬ p ∣ h.natAbs) (hi : i ≠ 0) (hj : j ≠ 0) :
    cell h p i j = 0 := by
  rw [cell,ite_eq_right]
  exact fun hd => hh ((dvd_pow_self _ (show min i j ≠ 0 by omega)).trans hd)

lemma edge_zero (ha : Under A U) (hp : p.Prime) :
    difference A p 0/(p:ℝ)^0 = 1 := by simp [difference,ha.one _ hp]

lemma prime_axes (ha : Under A U) (hb : Under B₀ V₀) (hp : p.Prime)
    (hh : ¬ p ∣ h.natAbs) (hm : 0 < m) :
    primeMean h A B₀ m p = edge A m p + edge B₀ m p - 1 := by
  have h₀ : 0 ∈ range m := mem_range.mpr hm
  rw [primeMean,← add_sum_erase _ _ h₀]
  have he : (∑ j ∈ range m, jointLocal h A B₀ p 0 j) = edge B₀ m p := by
    refine sum_congr rfl fun j _ => ?_
    rw [jointLocal,difference,ha.one p hp,one_mul,(cell_axial _ _ _).1,mul_one_div]
  rw [he]
  conv_rhs => lhs;lhs;rw [edge,← add_sum_erase _ _ h₀,edge_zero ha hp]
  have hi (i : ℕ) (hi : i ∈ (range m).erase 0) :
      (∑ j ∈ range m, jointLocal h A B₀ p i j) = difference A p i/(p:ℝ)^i := by
    rw [sum_eq_single_of_mem 0 h₀]
    · rw [jointLocal,show difference B₀ p 0 = 1 from hb.one p hp,mul_one,(cell_axial _ _ _).2,mul_one_div]
    intro j _ hj
    rw [jointLocal,cell_skip hh (mem_erase.mp hi).1 hj,mul_zero]
  rw [sum_congr rfl hi]
  ring

lemma edge_head (ha : Under A U) (hp : p.Prime) :
    ∑ i ∈ range 2, difference A p i / (p:ℝ)^i = 1+(A p 1-1)/p := by
  simp [sum_range_succ,difference,ha.one p hp]

lemma edge_error (ha : Under A U) (hu : Rising U) (hp : p.Prime)
    (hk : 1 ≤ K) (hv : 2*K ≤ p) (hg : ∀ j, |U p j| ≤ K^j) (hm : 2 ≤ m) :
    |edge A m p - (1+(A p 1-1)/p)| ≤ (2*K)^2 * (1/(p:ℝ)^2) := by
  have hp' := hp.pos
  have hx := zero_lt_one.trans_le hk
  have h₁ : K/p ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact hv
  obtain ⟨hs,ht⟩ := geometric_cap (by decide : 0 < 2) (by positivity) h₁
  have hn (j : ℕ) : 0 ≤ if 2 ≤ j then (K/p)^j else 0 := by split <;> positivity
  rw [edge,← edge_head ha hp,← sum_sdiff_eq_sub (range_mono hm)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans
    ((hs.sum_le_tsum _ (fun j _ => hn j)).trans (ht.trans_eq (by ring))))
  have hi : 2 ≤ j := le_of_not_gt fun he => (mem_sdiff.mp hj).2 (mem_range.mpr he)
  rw [ite_eq_left hi,div_pow,abs_div,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^j)]
  exact div_le_div_of_nonneg_right (((ha.diff hu hp _).trans (le_abs_self _)).trans (hg j))
    (by positivity)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

lemma Rising.unit_cost (h : Rising U) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ m : ℕ,
      (∑ j ∈ range m, U p j/(p:ℝ)^j) ≤ C := by
  obtain ⟨t,K,ht,hK,hun⟩ := h.uniform
  refine ⟨exp K,Real.exp_pos _,fun p hp m => ?_⟩
  refine le_trans ?_ ((hun p hp 0 ht.le (by norm_num) m).trans (Real.exp_le_exp.mpr
    (div_le_self hK.le (by exact_mod_cast hp.one_le))))
  exact sum_le_sum fun j _ => by
    rw [expSum,tiltWeight,Real.rpow_zero,abs_of_pos (h.pos hp _),mul_one_div]

lemma joint_local_coarse (hh : h ≠ 0) (hp : p.Prime)
    (ha : Under A U) (hb : Under B₀ V₀) (hu : Rising U) (hv : Rising V₀) (i j : ℕ) :
    |jointLocal h A B₀ p i j| ≤ (h.natAbs:ℝ)*(U p i/p^i)*(V₀ p j/p^j) := by
  have hp' := hp.pos
  have h₀ : 0 ≤ cell h p i j := by unfold cell;split <;> positivity
  rw [jointLocal,abs_mul,abs_mul,abs_of_nonneg h₀]
  exact (mul_le_mul (mul_le_mul (ha.diff hu hp i) (hb.diff hv hp j) (abs_nonneg _)
    (hu.pos hp i).le) (cell_le hh hp i j) h₀
    (mul_nonneg (hu.pos hp i).le (hv.pos hp j).le)).trans_eq (by ring)

lemma prime_coarse (hh : h ≠ 0) (hu : Rising U) (hv : Rising V₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ A B : ℕ → ℕ → ℝ,
      Under A U → Under B V₀ → ∀ m : ℕ, |primeMean h A B m p| ≤ C := by
  obtain ⟨C,hC,hc⟩ := hu.unit_cost
  obtain ⟨D,hD,hd⟩ := hv.unit_cost
  have h' := Int.natAbs_pos.mpr hh
  refine ⟨h.natAbs*C*D,by positivity,fun p hp A B ha hb m => ?_⟩
  have hn : 0 ≤ ∑ j ∈ range m, V₀ p j/(p:ℝ)^j :=
    sum_nonneg fun j _ => div_nonneg (hv.pos hp _).le (by positivity)
  have hf := mul_le_mul (mul_le_mul_of_nonneg_left (hc p hp m) (Nat.cast_nonneg h.natAbs))
    (hd p hp m) hn (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hf)
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => joint_local_coarse hh hp ha hb hu hv _ _

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

def loadAt (A B : ℕ → ℕ → ℝ) (p : ℕ) := (A p 1+B p 1-2)/(p:ℝ)

lemma load_lower (ha : Under A U) (hb : Under B₀ V₀) (hp : p.Prime) :
    -2/(p:ℝ) ≤ loadAt A B₀ p ∧ -1 ≤ loadAt A B₀ p := by
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hp₂ : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h : -2/(p:ℝ) ≤ loadAt A B₀ p := div_le_div_of_nonneg_right
    (by linarith only [ha.nn _ hp 1,hb.nn _ hp 1]) hp₀.le
  exact ⟨h,le_trans ((le_div_iff₀ hp₀).mpr (by linarith)) h⟩

lemma axes_est {x y u v a b : ℝ} (hp : 0 ≤ 1+u+v)
    (hx : |x-(1+u)| ≤ a) (hy : |y-(1+v)| ≤ b) :
    |x+y-1| ≤ 1+u+v+(a+b) := by
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

lemma prime_sharp (hh : h ≠ 0) (hu : Rising U) (hv : Rising V₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B V₀ → ∀ m : ℕ, 2 ≤ m →
        |primeMean h A B m p| ≤ 1+loadAt A B p + C*(1/(p:ℝ)^2) := by
  obtain ⟨K,hk,hu'⟩ := hu.growth
  obtain ⟨L,hl,hv'⟩ := hv.growth
  refine ⟨(2*K)^2+(2*L)^2,by positivity,?_⟩
  filter_upwards [hu',hv',eventually_gt_atTop h.natAbs,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*K),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*L)]
    with p h₁ h₂ hp' hK hL hp A B ha hb m hm
  have hh' : ¬ p ∣ h.natAbs := fun e => hp'.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hh) e)
  have he : 1+loadAt A B p = 1+(A p 1-1)/p+(B p 1-1)/p := by rw [loadAt];ring
  have h₀ : 0 ≤ 1+loadAt A B p := by linarith only [(load_lower ha hb hp).2]
  rw [prime_axes ha hb hp hh' (by omega),he,add_mul]
  exact axes_est (h₀.trans_eq he) (edge_error ha hu hp hk hK (h₁ hp) hm)
    (edge_error hb hv hp hl hL (h₂ hp) hm)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

def loadSum (A B : ℕ → ℕ → ℝ) (S : Finset ℕ) := ∑ p ∈ S, loadAt A B p

lemma joint_upper (hh : h ≠ 0) (hu : Rising U) (hv : Rising V₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, PrimeSet S → ∀ A B : ℕ → ℕ → ℝ,
    Under A U → Under B V₀ → ∀ m : ℕ, 2 ≤ m →
      |jointMean h S A B (rectangle S m)| ≤ exp (C+loadSum A B S) := by
  obtain ⟨D,hD,h₁⟩ := prime_coarse hh hu hv
  obtain ⟨K,hK,h₂⟩ := prime_sharp hh hu hv
  obtain ⟨P,hP⟩ := eventually_atTop.mp h₂
  let cost (p : ℕ) := if p < P then D else K*(1/(p:ℝ)^2)
  obtain ⟨C,hC,hc⟩ := uniform_error cost hK (by
    filter_upwards [eventually_ge_atTop P] with p hp _
    dsimp only [cost];rw [ite_eq_right (not_lt_of_ge hp),abs_of_nonneg (by positivity)])
  refine ⟨C,hC,fun S hs A B ha hb m hm => ?_⟩
  have hloc (p : ℕ) (hp : p ∈ S) : |primeMean h A B m p| ≤ exp (cost p+loadAt A B p) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rcases lt_or_ge p P with h|h
    · dsimp only [cost];rw [ite_eq_left h]
      refine (h₁ p (hs _ hp) A B ha hb m).trans ?_
      linarith only [(load_lower ha hb (hs _ hp)).2]
    dsimp only [cost];rw [ite_eq_right (not_lt_of_ge h)]
    exact (hP p h (hs _ hp) A B ha hb m hm).trans_eq (by ring)
  rw [joint_prod hh hs,Finset.abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) hloc).trans ?_
  rw [← Real.exp_sum,sum_add_distrib,Real.exp_le_exp]
  exact add_le_add ((le_abs_self _).trans (hc _ hs)) le_rfl

lemma loadSum_lower (ha : Under A U) (hb : Under B₀ V₀) (hs : PrimeSet S) :
    -2*Gain.Pairs.mass S ≤ loadSum A B₀ S := by
  rw [Gain.Pairs.mass,mul_sum,loadSum]
  exact sum_le_sum fun p hp => by rw [mul_one_div];exact (load_lower ha hb (hs _ hp)).1

lemma load_complement (ha : Under A U) (hb : Under B₀ V₀) (hs : PrimeSet S)
    (ht : T ⊆ S) :
    loadSum A B₀ T ≤ loadSum A B₀ S + 2*Gain.Pairs.mass (S \ T) := by
  have hh := loadSum_lower ha hb (hs.sub (show S \ T ⊆ S from sdiff_subset))
  rw [loadSum,sum_sdiff_eq_sub ht] at hh
  unfold loadSum
  linarith only [hh]

lemma loadSet (ha : Under A U) (hb : Under B₀ V₀) (hz : horizon H ≤ H) :
    loadSum A B₀ (baseSet H) ≤ loadSum A B₀ (primes H) + 2*Gain.Pairs.mass (outer H) := by
  rw [outer,band_sub]
  exact load_complement ha hb (primeSet_primes H) (primes_mono hz)

lemma load_nontrivial :
    ∀ᶠ H : ℕ in atTop, ∀ U V A B : ℕ → ℕ → ℝ, Under A U → Under B V →
      -4*center H ≤ loadSum A B (primes H) := by
  filter_upwards [mass_bound] with H hh U V A B ha hb
  exact le_trans (by linarith only [hh _ (Subset.refl _)]) (loadSum_lower ha hb (primeSet_primes H))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

def unitTerm (S : Finset ℕ) (A : ℕ → ℕ → ℝ) (d : ℕ) := profile S A d / d

def shortBox (H : ℕ) := short (baseSet H) (tenth H)
def fullBox (H : ℕ) := rectangle (baseSet H) H

lemma tenth_nn (H : ℕ) : 0 ≤ tenth H := by unfold tenth;positivity

lemma short_smooth (hd : d ∈ shortBox H) : smooth (baseSet H) d :=
  ((short_mem (tenth_nn H)).mp hd).1

lemma full_smooth (hd : d ∈ fullBox H) : smooth (baseSet H) d :=
  rect_smooth (head_primes H) hd

lemma short_subset : ∀ᶠ H : ℕ in atTop, shortBox H ⊆ fullBox H := by
  filter_upwards [tenth_zoom.cap] with H hh
  exact short_rect (head_primes H) (tenth_nn H) hh

lemma unit_eq (hu : Rising U) (hs : PrimeSet S) (hd : smooth S d) :
    unitTerm S U d = |profile S U d| * price 1 S d := by
  rw [unitTerm,price_one hd,mul_one_div,abs_of_nonneg (hu.under.pos hs d)]

structure BoxBudget (U : ℕ → ℕ → ℝ) (H : ℕ) (K E : ℝ) : Prop where
  total : ∀ T : Finset ℕ, T ⊆ fullBox H → ∑ d ∈ T, unitTerm (baseSet H) U d ≤ log H ^ K
  tail : ∑ d ∈ fullBox H \ shortBox H, unitTerm (baseSet H) U d ≤ log H ^ E
  left : ∑ d ∈ shortBox H, profile (baseSet H) U d ≤ (H:ℝ)^(1/5:ℝ)

lemma boxed (hu : Rising U) : ∃ K : ℝ, 0 < K ∧ ∀ E : ℝ,
    ∀ᶠ H : ℕ in atTop, BoxBudget U H K E := by
  obtain ⟨K,hK,h⟩ := horizon_zoom.rankin hu.toTame.free zero_le_one
  refine ⟨K,hK,fun E => ?_⟩
  filter_upwards [h,horizon_zoom.slope one_pos,rate_le K (show (0:ℝ)<1/10 by norm_num),
    horizon_fit.rankin_tail horizon_zoom tenth_zoom hu.toTame.free zero_le_one E,
    eventually_gt_atTop 0] with H hh ht hk hg hH
  have hs := head_primes H
  have hr := hh _ (Subset.refl _)
  constructor
  · intro T hT
    have hn (d) (hd : d ∈ T) := full_smooth (hT hd)
    rw [sum_congr rfl (fun d hd => unit_eq hu hs (hn d hd))]
    exact hr.le zero_le_one ht.1.le hn
  · have hn (d) (hd : d ∈ fullBox H \ shortBox H) := full_smooth (mem_sdiff.mp hd).1
    rw [sum_congr rfl (fun d hd => unit_eq hu hs (hn d hd))]
    exact hg _ (Subset.refl _) _ hn (fun d hd => le_of_not_ge (fun e =>
      (mem_sdiff.mp hd).2 ((short_mem (tenth_nn H)).mpr ⟨hn _ hd,e⟩)))
  have hab (d : ℕ) := abs_of_nonneg (hu.under.pos hs d)
  have he := hr.l1 le_rfl ht.1.le (tenth_nn H)
  change (∑ d ∈ shortBox H, |profile (baseSet H) U d|) ≤ log H ^ K * tenth H at he
  simp only [hab] at he
  exact he.trans ((mul_le_mul_of_nonneg_right hk (tenth_nn H)).trans_eq (by
    rw [tenth,← Real.rpow_add (Nat.cast_pos.mpr hH)]
    norm_num))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

lemma sum_dom {f : ℕ → ℕ → ℝ} {x y : ℕ → ℝ} {D : ℝ}
    (h : ∀ d ∈ S, ∀ e ∈ T, |f d e| ≤ D*x d*y e) :
    |∑ d ∈ S, ∑ e ∈ T, f d e| ≤ D*(∑ d ∈ S, x d)*(∑ e ∈ T, y e) := by
  conv_rhs => lhs;rw [mul_sum]
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (h d hd))

lemma joint_abs (hh : h ≠ 0) (hu : Rising U) (hv : Rising V₀)
    (ha : Under A U) (hb : Under B₀ V₀) (hs : PrimeSet S) (hd : smooth S d) (he : smooth S e) :
    |jointTerm h S A B₀ d e| ≤ h.natAbs * unitTerm S U d * unitTerm S V₀ e := by
  rw [jointTerm,abs_mul,abs_mul,abs_of_nonneg (coin_nn _ _ _)]
  refine (mul_le_mul (mul_le_mul (ha.coeff hu hs d) (hb.coeff hv hs e)
    (abs_nonneg _) (hu.under.pos hs _)) (coin_le hh hd.1 he.1)
    (coin_nn _ _ _) (mul_nonneg (hu.under.pos hs _) (hv.under.pos hs _))).trans_eq ?_
  unfold unitTerm
  ring

lemma two_pieces (h : S ⊆ T) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ T, ∑ e ∈ T, f d e) - (∑ d ∈ S, ∑ e ∈ S, f d e) =
      (∑ d ∈ T \ S, ∑ e ∈ T, f d e) + (∑ d ∈ S, ∑ e ∈ T \ S, f d e) := by
  simp_rw [sum_sdiff_eq_sub h]
  rw [sum_sub_distrib]
  ring

lemma BoxBudget.error (hh : h ≠ 0) (hu : Rising U) (hv : Rising V₀)
    (ha : Under A U) (hb : Under B₀ V₀) (hs : shortBox H ⊆ fullBox H)
    (h₁ : BoxBudget U H K E) (h₂ : BoxBudget V₀ H L E) :
    |jointMean h (baseSet H) A B₀ (fullBox H) - jointMean h (baseSet H) A B₀ (shortBox H)| ≤
    h.natAbs * log H ^ E * log H ^ L + h.natAbs * log H ^ K * log H ^ E := by
  have hpos (D : ℝ) := Real.rpow_nonneg (log_nn H) D
  have hx (S : Finset ℕ) : 0 ≤ ∑ e ∈ S, unitTerm (baseSet H) V₀ e :=
    sum_nonneg fun e _ => div_nonneg (hv.under.pos (head_primes H) _) (Nat.cast_nonneg _)
  have hj (d) (hd : d ∈ fullBox H) (e) (he : e ∈ fullBox H) :=
    joint_abs hh hu hv ha hb (head_primes H) (full_smooth hd) (full_smooth he)
  rw [jointMean,jointMean,two_pieces hs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (sum_dom (fun d hd e he => hj d (mem_sdiff.mp hd).1 e he)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁.tail (Nat.cast_nonneg _))
      (h₂.total _ (Subset.refl _)) (hx _) (mul_nonneg (Nat.cast_nonneg _) (hpos _))
  refine (sum_dom (fun d hd e he => hj d (hs hd) e (mem_sdiff.mp he).1)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁.total _ hs) (Nat.cast_nonneg _))
    h₂.tail (hx _) (mul_nonneg (Nat.cast_nonneg _) (hpos _))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

lemma box_change (hh : h ≠ 0) (hu : Rising U) (hv : Rising V₀) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B V₀ →
    |jointMean h (baseSet H) A B (shortBox H) - jointMean h (baseSet H) A B (fullBox H)| ≤ log H ^ E := by
  obtain ⟨K,hK,h₁⟩ := boxed hu
  obtain ⟨L,hL,h₂⟩ := boxed hv
  let D := E-K-L-1
  filter_upwards [h₁ D,h₂ D,short_subset,logs.eventually_ge_atTop 1,
    compare_power (2*h.natAbs) (show E-1 < E by linarith)]
    with H h₁ h₂ hs hl hg A B ha hb
  have hl' := zero_lt_one.trans_le hl
  rw [abs_sub_comm]
  refine (BoxBudget.error hh hu hv ha hb hs h₁ h₂).trans (le_trans ?_ hg)
  rw [mul_assoc,← Real.rpow_add hl',mul_assoc _ (log H ^ K),← Real.rpow_add hl',
    mul_assoc 2,two_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl
      (show D+L ≤ E-1 by unfold D;linarith)) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl
      (show K+D ≤ E-1 by unfold D;linarith)) (Nat.cast_nonneg _))

def brief (H : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ shortBox H, if d ∣ n then profile (baseSet H) (difference A) d else 0

def jointSum (h : ℤ) (H : ℕ) (W V : ℕ → ℝ) :=
  ∑ n ∈ link h H, W n * V (hop h n)

lemma brief_prod (h : ℤ) (H : ℕ) (A B : ℕ → ℕ → ℝ) :
    jointSum h H (brief H A) (brief H B) =
    ∑ d ∈ shortBox H, ∑ e ∈ shortBox H,
      profile (baseSet H) (difference A) d * profile (baseSet H) (difference B) e *
        ((occur h H d e).card:ℝ) := by
  unfold jointSum brief
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_comm _ ((occur h H d e).card:ℝ),← nsmul_eq_mul,← sum_const,occur,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : d ∣ n <;> by_cases he : e ∣ hop h n <;> simp [hd,he]

lemma brief_error (h : ℤ) (hu : Rising U) (hv : Rising V₀) (ha : Under A U)
    (hb : Under B₀ V₀) (H : ℕ) :
    |jointSum h H (brief H A) (brief H B₀) -
      H * jointMean h (baseSet H) A B₀ (shortBox H)| ≤
    (h.natAbs+2:ℝ) * (∑ d ∈ shortBox H, profile (baseSet H) U d) *
      (∑ e ∈ shortBox H, profile (baseSet H) V₀ e) := by
  rw [brief_prod,jointMean,mul_sum,← sum_sub_distrib]
  conv_lhs => simp only [mul_sum,← sum_sub_distrib]
  refine sum_dom fun d hd e he => ?_
  rw [jointTerm,mul_left_comm (H:ℝ),← mul_sub,abs_mul,abs_mul]
  have hs := head_primes H
  refine (mul_le_mul (mul_le_mul (ha.coeff hu hs d) (hb.coeff hv hs e) (abs_nonneg _)
    (hu.under.pos hs d)) (occur_est h H (short_smooth hd).1 (short_smooth he).1)
    (abs_nonneg _) (mul_nonneg (hu.under.pos hs d) (hv.under.pos hs e))).trans_eq ?_
  ring

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

lemma brief_filter (H n : ℕ) (A : ℕ → ℕ → ℝ) :
    brief H A n = ∑ d ∈ (shortBox H).filter (fun d => d ∣ n),
      profile (baseSet H) (difference A) d := by rw [brief,sum_filter]

lemma brief_sub (hn : 0 < n) (H : ℕ) :
    (shortBox H).filter (fun d => d ∣ n) ⊆ divisors (baseSet H) n := by
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd',hn.ne'⟩,short_smooth hd⟩

lemma brief_eq (hn : n ∈ Icc 1 H) (he : n ∉ oversized horizon tenth H) (A : ℕ → ℕ → ℝ) :
    brief H A n = profile (baseSet H) A n := by
  have hs := head_primes H
  have hn' : 0 < n := (mem_Icc.mp hn).1
  have hu : (small (baseSet H) n:ℝ) ≤ tenth H := le_of_not_gt fun h =>
    he (mem_filter.mpr ⟨hn,h⟩)
  rw [brief_filter,invert hs hn',divsum]
  congr 1
  apply Subset.antisymm (brief_sub hn' H)
  intro d hd
  obtain ⟨ht,hf⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨(short_mem (tenth_nn H)).mpr
    ⟨hf,(Nat.cast_le.mpr (Nat.le_of_dvd (small_pos hs n)
      (small_full hs hn' hd))).trans hu⟩,(Nat.mem_divisors.mp ht).1⟩

lemma brief_abs (ha : Under A U) (hu : Rising U) (H : ℕ) (hn : 0 < n) :
    |brief H A n| ≤ prodAt (pad U 1) n := by
  rw [brief_filter]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
    (brief_sub hn H) (fun _ _ _ => abs_nonneg _)).trans ?_)
  exact (ha.truncate hu (head_primes H) hn).trans ((hu.pad 1).le_prodAt (head_primes H) _)

lemma brief_est (hh : h ≠ 0) (hu : Rising U) (hv : Rising V₀) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B V₀ →
      |jointSum h H (brief H A) (brief H B) - H*jointMean h (baseSet H) A B (fullBox H)| ≤
        rate H E := by
  obtain ⟨K,_,h₁⟩ := boxed hu
  obtain ⟨L,_,h₂⟩ := boxed hv
  filter_upwards [h₁ 0,h₂ 0,box_change hh hu hv (E-1),
    absorb_rate (h.natAbs+2) (E-1) (show (2:ℝ)/5 < 1 by norm_num),
    rate_compare 2 (show E-1 < E by linarith),eventually_gt_atTop 0]
    with H h₁ h₂ he hs hd hH A B ha hb
  have hn : 0 ≤ ∑ e ∈ shortBox H, profile (baseSet H) V₀ e :=
    sum_nonneg fun _ _ => hv.under.pos (head_primes H) _
  have x := brief_error h hu hv ha hb H
  have h₃ := (mul_le_mul (mul_le_mul_of_nonneg_left h₁.left
    (by positivity : (0:ℝ) ≤ h.natAbs+2)) h₂.left hn (by positivity))
  rw [mul_assoc _ ((H:ℝ)^(1/5:ℝ)),← Real.rpow_add (Nat.cast_pos.mpr hH),
    show (1:ℝ)/5+1/5=2/5 by norm_num] at h₃
  rw [two_mul] at hd
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add (x.trans (h₃.trans hs)) ?_) hd)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg H)]
  exact mul_le_mul_of_nonneg_left (he _ _ ha hb) (Nat.cast_nonneg _)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

lemma sum_bound_except {x y v : ℕ → ℝ}
    (h₁ : ∀ n ∈ link h H, n ∉ S → x n ≤ y n)
    (h₂ : ∀ n ∈ link h H, x n - y n ≤ v n) :
    (∑ n ∈ link h H, x n) ≤
      (∑ n ∈ link h H, y n) + ∑ n ∈ link h H ∩ S, v n := by
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  have he : link h H ∩ S = (link h H).filter fun n => n ∈ S := by ext;simp
  rw [he,sum_filter]
  refine sum_le_sum fun n hn => ?_
  split
  · exact h₂ n hn
  next h' => exact sub_nonpos.mpr (h₁ n hn h')

lemma prodAt_pad (hu : Rising U) (n : ℕ) :
    prodAt U n ≤ prodAt (pad U 1) n := by
  refine prod_le_prod₀ (fun p hp => (hu.pos (factors_prime _ _ hp) _).le) ?_
  exact fun p hp => le_mul_of_one_le_left (hu.pos (factors_prime _ p hp) _).le (poly_ge _ _ _)

lemma under_pad (ha : Under A U) (hu : Rising U) (H n : ℕ) :
    profile (baseSet H) A n ≤ prodAt (pad U 1) n :=
  (ha.bound (head_primes H) n).trans ((hu.le_prodAt (head_primes H) n).trans (prodAt_pad hu n))

def removed (h : ℤ) (H : ℕ) :=
  oversized horizon tenth H ∪ shiftedSet h (oversized horizon tenth) H

lemma removed_sparse (h : ℤ) : Sparse (removed h) := by
  have ho := sparse_over horizon_fit horizon_zoom tenth_zoom
  exact ho.union (ho.shift h)

lemma pad_light (hu : Rising U) (M : ℕ) :
    Light (prodAt (pad U 1)) (prodAt (pad (poly M) 1)) := by
  rw [pad_poly]
  exact (hu.pad _).light _

lemma transfer_brief (h : ℤ) (hu : Rising U) (M : ℕ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
      jointSum h H (profile (baseSet H) A) (profile (baseSet H) B) ≤
        jointSum h H (brief H A) (brief H B) + rate H E := by
  have hv := poly_envelope M
  filter_upwards [(pad_light hu M).sparse (removed_sparse h) (E-1),
    rate_compare 2 (show E-1 < E by linarith)] with H he hh A B ha hb
  let T := link h H ∩ removed h H
  have hx : (∑ n ∈ T, 2*(prodAt (pad U 1) n * prodAt (pad (poly M) 1) (hop h n))) ≤
      rate H E := by
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (he h T inter_subset_left inter_subset_right)
      (by norm_num : (0:ℝ) ≤ 2)).trans hh
  refine le_trans ?_ (add_le_add le_rfl hx)
  refine sum_bound_except ?_ ?_
  · intro n hn h'
    have ht : n ∉ oversized horizon tenth H := fun e => h' (mem_union_left _ e)
    have ht' : hop h n ∉ oversized horizon tenth H := fun e =>
      h' (mem_union_right _ (mem_filter.mpr ⟨hn,e⟩))
    rw [brief_eq (link_left _ _ hn) ht,brief_eq (link_right hn) ht']
  intro n hn
  have hn' := link_mem.mp hn
  have h₁ := mul_le_mul (under_pad ha hu H n) (under_pad hb hv H (hop h n))
    (hb.pos (head_primes H) _) (zero_le_one.trans ((hu.pad 1).one_le _))
  have h₂ := mul_le_mul (brief_abs ha hu H hn'.1.1) (brief_abs hb hv H hn'.2.1)
    (abs_nonneg _) (zero_le_one.trans ((hu.pad 1).one_le _))
  rw [← abs_mul] at h₂
  linarith only [h₁,(abs_le.mp h₂).1]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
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

lemma Under.prod_nn (ha : Under A U) (n : ℕ) : 0 ≤ prodAt A n := ha.pos (factors_prime n) _

lemma Under.prod_le (ha : Under A U) (n : ℕ) : prodAt A n ≤ prodAt U n :=
  ha.bound (factors_prime n) n

lemma transfer_outer (h : ℤ) (hu : Rising U) (M : ℕ) (hd : 0 < δ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
      jointSum h H (prodAt A) (prodAt B) ≤
        log H ^ (2*δ) * jointSum h H (profile (baseSet H) A) (profile (baseSet H) B) + rate H E := by
  have hv := poly_envelope M
  let F (H : ℕ) := oversizedOuter U δ H ∪ shiftedSet h (oversizedOuter (poly M) δ) H
  have hF : Sparse F := (sparse_outer hu hd).union ((sparse_outer hv hd).shift h)
  filter_upwards [(hu.light M).sparse hF E,horizon_zoom.cap,logs.eventually_gt_atTop 0]
    with H he hz hl A B ha hb
  have hx := he h (link h H ∩ F H) inter_subset_left inter_subset_right
  refine le_trans ?_ (add_le_add le_rfl hx)
  rw [jointSum,jointSum,mul_sum]
  refine sum_bound_except ?_ ?_
  · intro n hn h'
    have ht : n ∉ oversizedOuter U δ H := fun e => h' (mem_union_left _ e)
    have ht' : hop h n ∉ oversizedOuter (poly M) δ H := fun e =>
      h' (mem_union_right _ (mem_filter.mpr ⟨hn,e⟩))
    refine (mul_le_mul (ha.drop_outer (link_left _ _ hn) hz ht) (hb.drop_outer (link_right hn) hz ht')
      (hb.prod_nn _) (mul_nonneg (ha.pos (head_primes H) _) (by positivity))).trans_eq ?_
    rw [two_mul,Real.rpow_add hl]
    ring
  intro n hn
  refine (sub_le_self _ (mul_nonneg (by positivity)
    (mul_nonneg (ha.pos (head_primes H) _) (hb.pos (head_primes H) _)))).trans ?_
  exact mul_le_mul (ha.prod_le _) (hb.prod_le _) (hb.prod_nn _) (hu.under.prod_nn _)

lemma small_joint (hh : h ≠ 0) (hu : Rising U) (M : ℕ) (E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
    jointSum h H (profile (baseSet H) A) (profile (baseSet H) B) ≤
      H * exp (C+loadSum A B (baseSet H)) + rate H E := by
  have hv := poly_envelope M
  obtain ⟨C,hC,hc⟩ := joint_upper hh hu hv
  refine ⟨C,hC,?_⟩
  filter_upwards [brief_est hh hu hv (E-1),transfer_brief h hu M (E-1),
    rate_compare 2 (show E-1 < E by linarith),eventually_ge_atTop 2]
    with H he ht hl hH A B ha hb
  have hu' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (hc _ (head_primes H) _ _ ha hb H hH)) (Nat.cast_nonneg H)
  change (H:ℝ) * jointMean h (baseSet H) A B (fullBox H) ≤ _ at hu'
  linarith only [hu',hl,ht _ _ ha hb,(abs_le.mp (he _ _ ha hb)).2]

end OGP.Model
end
end
