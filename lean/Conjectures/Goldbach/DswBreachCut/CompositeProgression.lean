import Conjectures.Goldbach.DswBreachCut.DividedCorrection

/- CompositeLevel -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}

open FruitG1.LeftGram
variable {G : F[X]}


def pairs (S : Finset (M F z)) := (S ×ˢ S).filter fun p => IsCoprime p.1.val p.2.val

lemma pairs_card (S : Finset (M F z)) :
    ((pairs S).card:ℝ) ≤ (Fintype.card F:ℝ)^(2*z) := by
  have ht := card_le_univ (pairs S)
  rw [Fintype.card_prod,card_M,← pow_add,← two_mul] at ht
  exact_mod_cast ht

omit [Fintype F] in
lemma unit_pair (hp : p ∈ pairs S) : IsCoprime p.1.val p.2.val := (mem_filter.mp hp).2

def admissible (S : Finset (M F z)) (j : ℕ) (h : F[X]) :=
  ∀ P ∈ S, sealedAt j h P.val

omit [Fintype F] in
lemma factors (ha : admissible S j h) (hp : p ∈ pairs S) :
    sealedAt j h p.1.val ∧ sealedAt j h p.2.val :=
  ⟨ha _ (mem_product.mp (mem_filter.mp hp).1).1,ha _ (mem_product.mp (mem_filter.mp hp).1).2⟩

omit [Fintype F] in
lemma small_pair (ha : admissible S j h) (hp : p ∈ pairs S) (hs : s < j) (J : M F s) :
    IsCoprime J.val (p.1.val*p.2.val) :=
  (small_unit (factors ha hp).1 hs J).mul_right (small_unit (factors ha hp).2 hs J)

def drop (p : M F z × M F z) (D : M F r) :=
  (FruitG1.Selberg.content (p.1.val*p.2.val) D.val).natDegree

def level (p : M F z × M F z) (W : F[X]) (D : M F r) (J : M F s) : F[X] :=
  if IsCoprime D.val (p.1.val*p.2.val) then
    p.1.val*p.2.val*(W / FruitG1.Selberg.content W (D.val*J.val))
  else levelMod 1 (p.1.val*p.2.val*W) (D.val*J.val)

omit [Fintype F] in
lemma drop_le (p : M F z × M F z) (D : M F r) : drop p D ≤ r := by
  have ht := natDegree_le_of_dvd (content_spec (p.1.property.1.mul p.2.property.1)
    D.val).2.1 D.property.1.ne_zero
  rw [D.property.2] at ht
  exact ht

omit [Fintype F] in
lemma content_le (hn : N.Monic) (hw : W.Monic) (hc : IsCoprime J.val N) (D : M F r) :
    (FruitG1.Selberg.content (N*W) (D.val*J.val)).natDegree ≤
      (FruitG1.Selberg.content N D.val).natDegree+W.natDegree := by
  let G := FruitG1.Selberg.content (N*W) (D.val*J.val)
  obtain ⟨hd,he,_⟩ := content_spec (hn.mul hw) (D.val*J.val)
  have hg : G ∣ N*W := ((mem_monicDivisors_iff (hn.mul hw).ne_zero).mp hd).2
  have h₁ : G ∣ D.val*W := by
    obtain ⟨u,v,hu⟩ := hc
    have hx := dvd_add (dvd_mul_of_dvd_right he (u*W)) (dvd_mul_of_dvd_right hg (v*D.val))
    convert hx using 1
    linear_combination -D.val*W*hu
  obtain ⟨ha,_,u,v,hu⟩ := content_spec hn D.val
  have h₂ : G ∣ FruitG1.Selberg.content N D.val*W := by
    rw [hu,add_mul,mul_assoc,mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right hg _)
  have hm := ((mem_monicDivisors_iff hn.ne_zero).mp ha).1
  exact (natDegree_le_of_dvd h₂ (hm.mul hw).ne_zero).trans_eq (hm.natDegree_mul hw)

omit [Fintype F] in
lemma level_info (ha : admissible S j h) (hp : p ∈ pairs S) (hw : W.Monic)
    (hhw : IsCoprime h W) (D : M F r) (J : M F s) (hs : s < j) :
    (level p W D J).Monic ∧ IsCoprime (level p W D J) h ∧
      2*z ≤ (level p W D J).natDegree+drop p D := by
  have hm := p.1.property.1.mul p.2.property.1
  have hc := ((factors ha hp).1.1.mul_left (factors ha hp).2.1).mul_left hhw.symm
  have hd : (p.1.val*p.2.val).natDegree = 2*z := by
    rw [p.1.property.1.natDegree_mul p.2.property.1,p.1.property.2,p.2.property.2,two_mul]
  unfold level
  split
  · obtain ⟨h₁,h₂,h₃⟩ := level_spec hm hw (D.property.1.mul J.property.1)
    exact ⟨h₁,hc.of_isCoprime_of_dvd_left h₃,hd.symm.trans_le
      ((natDegree_le_of_dvd h₂ h₁.ne_zero).trans (Nat.le_add_right ..))⟩
  · obtain ⟨h₁,_,h₃⟩ := level_spec (monic_one : (1:F[X]).Monic) (hm.mul hw)
      (D.property.1.mul J.property.1)
    rw [one_mul] at h₃
    refine ⟨h₁,hc.of_isCoprime_of_dvd_left h₃,?_⟩
    obtain ⟨h₄,he,_⟩ := div_monic_of_mem_monicDivisors (hm.mul hw)
      (content_spec (hm.mul hw) (D.val*J.val)).1
    have h₅ := ((mem_monicDivisors_iff (hm.mul hw).ne_zero).mp
      (content_spec (hm.mul hw) (D.val*J.val)).1).1
    have ht := congrArg natDegree he
    rw [hm.natDegree_mul hw,h₅.natDegree_mul h₄,hd] at ht
    have hl := content_le hm hw (small_pair ha hp hs J) D
    rw [levelMod,one_mul,drop]
    omega


lemma drop_mass (p : M F z × M F z) (r : ℕ) (bud : Budget F n e B) (hz : z ≤ n) :
    (∑ D : M F r, (Fintype.card F:ℝ)^(drop p D)) ≤ B*(Fintype.card F:ℝ)^r := by
  let q := (Fintype.card F:ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  let N := p.1.val*p.2.val
  have hn : N.Monic := p.1.property.1.mul p.2.property.1
  have hc := bud.loss N hn.ne_zero (by
    unfold N
    rw [p.1.property.1.natDegree_mul p.2.property.1,p.1.property.2,p.2.property.2]
    omega)
  let f := fun (D : M F r) (G : F[X]) => if G ∣ D.val then q^G.natDegree else 0
  apply le_trans (b := ∑ D : M F r, ∑ G ∈ monicDivisors N, f D G)
  · refine sum_le_sum fun D _ => ?_
    obtain ⟨ha,hd,_⟩ := content_spec hn D.val
    apply le_trans _ (single_le_sum (f := f D)
      (fun G _ => by dsimp [f];split <;> positivity) ha)
    rw [show f D (FruitG1.Selberg.content N D.val) =
      q^(FruitG1.Selberg.content N D.val).natDegree from ite_eq_left hd]
    exact le_rfl
  rw [sum_comm]
  apply le_trans (b := ∑ _G ∈ monicDivisors N, q^r)
  · refine sum_le_sum fun G hG => ?_
    have hm := ((mem_monicDivisors_iff hn.ne_zero).mp hG).1
    unfold f
    by_cases h : G.natDegree ≤ r
    · rw [← sum_filter,sum_const,Conjectures.Goldbach.DswProp26Analytic.card_M_dvd_eq hm h,
        nsmul_eq_mul,Nat.cast_pow]
      unfold q
      rw [← pow_add,Nat.sub_add_cancel h]
    have hne (D : M F r) : ¬ G ∣ D.val := fun hd =>
      h ((natDegree_le_of_dvd hd D.property.1.ne_zero).trans_eq D.property.2)
    simp only [hne,ite_false,sum_const_zero]
    positivity
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem expanded (ψ : AddChar F ℂ) (ha : admissible S j h) (hp : p ∈ pairs S) (hw : W.Monic)
    (D : M F r) (J : M F s) (hy : b ≤ Y) (hk : k < j) (hr : r+s < b) (hs : s ≤ k)
    (hd : d+(r+s) = 2*z+W.natDegree+Y) (a : F[X]) :
    (∑ C : M F k, ∑ ξ ∈ frequencies F b, ∑ U : M F Y,
      layerTerm ψ (p.1.val*p.2.val*W*U.val) h a ξ.val C.val J D) =
      (moebius F J.val:ℂ) * (Fintype.card F:ℂ)^(r+s) *
        (if D.val ∣ a then ∑ x ∈ frequencies F (b-s-r),
          FruitG1.Cusp.completeSum ψ (level p W D J) h d (k-s) (x.val*(a/D.val)) else 0) := by
  have hm := p.1.property.1.mul p.2.property.1
  have he : (p.1.val*p.2.val).natDegree = 2*z := by
    rw [p.1.property.1.natDegree_mul p.2.property.1,p.1.2.2,p.2.2.2,two_mul]
  unfold level
  by_cases hc : IsCoprime D.val (p.1.val*p.2.val)
  · rw [ite_eq_left hc]
    exact layer_sum ψ h a hm hw D J (fun _ => hc.mul_left (small_pair ha hp (by omega) J))
      (by omega) (by omega) (by omega) (by omega)
  · rw [ite_eq_right hc]
    have hs' := layer_sum (t := b-s-r) (g := k-s) (b := b) (Y := Y) (d := d)
      (k := k) ψ h a (monic_one : (1:F[X]).Monic) (hm.mul hw) D J
      (fun _ => isCoprime_one_right) (by omega)
      (by rw [hm.natDegree_mul hw,he,natDegree_one];omega) (by omega) (by omega)
    simpa only [one_mul] using hs'

end DswBreach.Overlap
end
end

/- CompositeLow -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}

open FruitG1.LeftGram
variable {G : F[X]}


def excluded (p : M F z × M F z) (j : ℕ) : Finset F[X] :=
  ((monicDivisors p.1.val) ∪ (monicDivisors p.2.val)).filter fun G => j ≤ G.natDegree

lemma excluded_card (bud : Budget F n e B) (hz : z ≤ n) (p : M F z × M F z) (j : ℕ) :
    ((excluded p j).card:ℝ) ≤ 2*B := by
  have hc : (excluded p j).card ≤ 2*B := by
    rw [two_mul]
    exact (card_filter_le _ _).trans ((card_union_le _ _).trans
      (Nat.add_le_add (bud.loss _ p.1.property.1.ne_zero (by rw [p.1.property.2];omega))
        (bud.loss _ p.2.property.1.ne_zero (by rw [p.2.property.2];omega))))
  exact_mod_cast hc

omit [Fintype F] in
lemma excluded_member (ha : admissible S j h) (hp : p ∈ pairs S) (D : M F r)
    (he : ¬IsCoprime D.val (p.1.val*p.2.val)) :
    ∃ G ∈ excluded p j, G ∣ D.val := by
  have hu (P : M F z) (hs : sealedAt j h P.val) (hc : ¬IsCoprime D.val P.val) :
      ∃ G ∈ monicDivisors P.val, j ≤ G.natDegree ∧ G ∣ D.val := by
    obtain ⟨hg,hd,t,t',he⟩ := content_spec P.property.1 D.val
    exact ⟨_,hg,hs.2 _ hg (fun e => hc ⟨t,t',he.symm.trans e⟩),hd⟩
  by_cases hc : IsCoprime D.val p.1.val
  · obtain ⟨G,hg,hg',hd⟩ := hu _ (factors ha hp).2 (fun h' => he (hc.mul_right h'))
    exact ⟨G,mem_filter.mpr ⟨mem_union_right _ hg,hg'⟩,hd⟩
  obtain ⟨G,hg,hg',hd⟩ := hu _ (factors ha hp).1 hc
  exact ⟨G,mem_filter.mpr ⟨mem_union_left _ hg,hg'⟩,hd⟩

lemma divided_pair (hG : G ∈ excluded p j) (bud : Budget F n e B) (hψ : ψ ≠ 1)
    (hc : IsCoprime p.1.val p.2.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hb' : b+j ≤ 2*z) (hgap : H+b ≤ z+2*j)
    (L : M F r → F[X]) (hL : ∀ D, (L D).Monic ∧ 2*z ≤ (L D).natDegree+r) :
    (∑ D ∈ contains G r,
      ‖leftGram (L D) (effective ψ p.1.val p.2.val D.val z H b f)‖) ≤
      Low.lowCoeff B*(Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  obtain ⟨hg,hj⟩ := mem_filter.mp hG
  have hs : G ≠ 0 ∧ (G ∣ p.1.val ∨ G ∣ p.2.val) := by
    rcases mem_union.mp hg with h₁|h₂
    · obtain ⟨hm,hd⟩ := (mem_monicDivisors_iff p.1.property.1.ne_zero).mp h₁
      exact ⟨hm.ne_zero,Or.inl hd⟩
    obtain ⟨hm,hd⟩ := (mem_monicDivisors_iff p.2.property.1.ne_zero).mp h₂
    exact ⟨hm.ne_zero,Or.inr hd⟩
  apply le_trans _ (effective_mass hs.1 hj hs.2 bud.loss hψ hc hz hn hb hr hf hb')
  rw [mul_sum]
  refine sum_le_sum fun D hD => ?_
  have hd := natDegree_le_of_dvd (mem_filter.mp hD).2 D.property.1.ne_zero
  rw [D.2.2] at hd
  obtain ⟨hm,hl⟩ := hL D
  apply (leftGram_le _ _ hm.ne_zero (dvd_refl _) _).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (Nat.one_le_cast.mpr Fintype.card_pos) (by omega)) (by positivity)

lemma low_cost (bud : Budget F n e B) :
    (1+2*(B:ℝ))*Low.lowCoeff B ≤ ((Fintype.card F:ℝ)^e)^94 := by
  have h₁ := Low.Cap.num3 bud.constant (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have h₂ := Low.Cap.num3 bud.constant (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hB := Low.Cap.small bud.constant (by positivity) bud.bound
  have hc := h₂.prod ((hB.power 2).plus (h₂.prod ((hB.power 2).plus h₁)))
  exact ((h₁.plus (h₂.prod hB)).prod hc).raise (by decide)


lemma low_pair (ha : admissible S j h) (hp : p ∈ pairs S)
    (bud : Budget F n e B) (hψ : ψ ≠ 1) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hb' : b+j ≤ 2*z) (hgap : H+b ≤ z+2*j)
    (hw : W.Monic) (hhw : IsCoprime h W) (J : M F s) (hs : s < j) (hl : f ≤ 2*z) :
    (∑ D : M F r, ‖leftGram (level p W D J) (effective ψ p.1.val p.2.val D.val z H b f)‖) ≤
      (1+2*(B:ℝ))*Low.lowCoeff B*(Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  let L := fun D : M F r => level p W D J
  let w := fun D : M F r => effective ψ p.1.val p.2.val D.val z H b f
  let g := fun D : M F r => ‖leftGram (L D) (w D)‖
  let q := (Fintype.card F:ℝ)
  have h₀ : 0 ≤ Low.lowCoeff B*q^(f+2*H+b-r+1) := by unfold Low.lowCoeff q;positivity
  have hu : ∀ D, (L D).Monic ∧ 2*z ≤ (L D).natDegree+r := by
    intro D
    obtain ⟨hm,_,h₁⟩ := level_info ha hp hw hhw D J hs
    exact ⟨hm,h₁.trans (Nat.add_le_add_left (drop_le p D) _)⟩
  have hbase (D : M F r) : g D ≤ (∑ y, ‖w D y‖^2) +
      ∑ G ∈ excluded p j, if G ∣ D.val then g D else 0 := by
    by_cases hx : IsCoprime D.val (p.1.val*p.2.val)
    · apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => by unfold g;split <;> positivity)
      have ht := leftGram_le (L D) (p.1.val*p.2.val)
        (mul_ne_zero p.1.property.1.ne_zero p.2.property.1.ne_zero)
        (by unfold L level; rw [ite_eq_left hx]; exact dvd_mul_right ..) (w D)
      rwa [p.1.property.1.natDegree_mul p.2.property.1,p.1.property.2,p.2.property.2,← two_mul,
        Nat.sub_eq_zero_of_le hl,pow_zero,one_mul] at ht
    obtain ⟨G,hG,hd⟩ := excluded_member ha hp D hx
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (single_le_sum (f := fun G => if G ∣ D.val then g D else 0)
      (fun _ _ => by unfold g;split <;> positivity) hG)
    rw [ite_eq_left hd]
  apply (sum_le_sum (fun D _ => hbase D)).trans
  rw [sum_add_distrib,sum_comm (t := excluded p j),mul_assoc,add_mul,one_mul]
  refine add_le_add (Low.effective_mass bud.loss hψ (unit_pair hp) hz hn hb hr hf (by omega)) ?_
  simp_rw [← sum_filter]
  apply (sum_le_card_nsmul _ _ _ fun _ hG => divided_pair hG bud hψ (unit_pair hp)
    hz hn hb hr hf hb' hgap L hu).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (excluded_card bud hn p j) h₀

theorem low_all (ha : admissible S j h)
    (bud : Budget F n e B) (hψ : ψ ≠ 1) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hb' : b+j ≤ 2*z) (hgap : H+b ≤ z+2*j)
    (hw : W.Monic) (hhw : IsCoprime h W) (J : M F s) (hs : s < j) (hl : f ≤ 2*z) :
    (∑ p ∈ pairs S, ∑ D : M F r,
      ‖leftGram (level p W D J) (effective ψ p.1.val p.2.val D.val z H b f)‖) ≤
      (1+2*(B:ℝ))*Low.lowCoeff B*(Fintype.card F:ℝ)^(2*z+f+2*H+b-r+1) := by
  apply le_trans (sum_le_card_nsmul _ _ _ fun p hp =>
    low_pair ha hp bud hψ hz hn hb hr hf hb' hgap hw hhw J hs hl)
  rw [nsmul_eq_mul,show 2*z+f+2*H+b-r+1 = 2*z+(f+2*H+b-r+1) by omega,
    pow_add _ (2*z) (f+2*H+b-r+1),mul_left_comm _ ((1+2*(B:ℝ))*Low.lowCoeff B)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pairs_card S) (by positivity))
    (by unfold Low.lowCoeff;positivity)

end DswBreach.Overlap
end
end

/- CompositeLeft -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}

open FruitG1.LeftGram
variable {G : F[X]}


open DswBreach.Switch DswBreach.Switch.Central DswBreach.Switch.Central.Shell
variable {δ x₀ : ℕ}

def cells (S : Finset (M F z)) := (pairs S).image Low.forget

lemma cells_free (ha : admissible S j h) (hr : r < j) (D : M F r) :
    cells S ⊆ free D.val z ×ˢ free D.val z := by
  intro p hp
  obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
  have hc := factors ha hp₁
  exact mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_monics.mpr p.1.property,(small_unit hc.1 hr D).symm⟩,
     mem_filter.mpr ⟨mem_monics.mpr p.2.property,(small_unit hc.2 hr D).symm⟩⟩

omit [Fintype F] in
lemma cells_coprime {p : F[X] × F[X]} (hp : p ∈ cells S) : IsCoprime p.1 p.2 := by
  obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
  exact unit_pair hp₁

def mixedGram (ψ : AddChar F ℂ) (z H b f r : ℕ) (S : Finset (M F z)) (L : M F r → F[X]) :=
  ∑ p ∈ pairs S, ∑ D : M F r,
    ‖leftGram (p.1.val*p.2.val*L D) (effective ψ p.1.val p.2.val D.val z H b f)‖

lemma mixedGram_eq (ψ : AddChar F ℂ) (H δ x k r : ℕ) (S : Finset (M F (H+δ))) (W : F[X]) :
    mixedGram ψ (H+δ) H (δ+x) (2*(H+δ)+k) r S (fun _ => W) =
      leftTotal W ψ H δ x k r (fun _ => cells S) := by
  rw [mixedGram,sum_comm,leftTotal]
  refine sum_congr rfl fun D _ => ?_
  rw [cells,sum_image (Low.forget_inj F _).injOn]
  rfl

lemma mixedGram_mono (ψ : AddChar F ℂ) (z H b f r : ℕ) (S : Finset (M F z)) (L : M F r → F[X])
    {T : Finset F[X]} (ht : ∀ D, L D ∈ T) :
    mixedGram ψ z H b f r S L ≤ ∑ W ∈ T, mixedGram ψ z H b f r S (fun _ => W) := by
  unfold mixedGram
  rw [sum_comm (s := T)]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm (s := T)]
  exact sum_le_sum fun D _ => single_le_sum (fun _ _ => norm_nonneg _) (ht D)

theorem mixedGram_bound {S : Finset (M F (H+δ))} (ha : admissible S j h) (hrj : r < j) (hp : Ledger.Layout H δ (x₀-H) M₀)
    (hH : δ+x₀ ≤ 2*H+M₀) (he : k+2*r+1 = x₀)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hB : 1 ≤ B) (ht : Ledger.Data.bound k (H+δ) x₀ ≤ n) (hk : lossAt F n B)
    (L : M F r → F[X]) {T : Finset F[X]} (hT : ∀ D, L D ∈ T) :
    mixedGram ψ (H+δ) H (δ+x₀) (2*(H+δ)+k) r S L ≤
      T.card * leftCoeff (Fintype.card F) B n ((δ+x₀-r:ℕ):ℝ) r k *
        (Fintype.card F:ℝ)^(2*(H+δ)+(2*(H+δ)+k)+2*H+(δ+x₀)-r+M₀+6) := by
  apply (mixedGram_mono _ _ _ _ _ _ _ _ hT).trans
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun W _ => ?_
  rw [mixedGram_eq]
  apply le_of_mul_le_mul_left _ (show 0 < ((Fintype.card F:ℝ)^r)^2 by positivity)
  apply (left_estimate hp W hH (by omega) he hψ ho hB ht hk
    _ (cells_free ha hrj) (fun _ _ h => cells_coprime h)).trans
  rw [mul_left_comm _ (leftCoeff ..),← pow_mul,← pow_add]
  exact le_of_eq (by congr 2;unfold budget;omega)

theorem fixed_bound {S : Finset (M F (H+δ))} (ha : admissible S j h) (hrj : r < j) (bud : Budget F n e B) (hp : Low.Fit (H+δ) H (δ+x₀) M₀)
    (hz : H+δ ≤ n) (hb : δ+x₀ ≤ n) (he : k+2*r+1 = x₀)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (L : M F r → F[X]) {T : Finset F[X]} (hT : ∀ D, L D ∈ T)
    (ht : T.card ≤ B) :
    mixedGram ψ (H+δ) H (δ+x₀) (2*(H+δ)+k) r S L ≤
      (Fintype.card F:ℝ)^(((2*(H+δ)+(2*(H+δ)+k)+2*H+(δ+x₀)-r+M₀:ℕ):ℝ)+100*e) := by
  have hl := hp.lay
  rw [show H+δ-H = δ by omega,show δ+x₀-(H+δ) = x₀-H by omega] at hl
  apply Low.absorb bud (mixedGram_bound ha hrj hl hp.size he hψ ho (Low.budget_one bud)
    (by unfold Ledger.Data.bound;omega) bud.loss L hT)
  · exact (Low.budget_cost bud (by omega) (by omega) (by omega) ht).1
  omega

theorem left_bound (ha : admissible S j h) (bud : Budget F n e B) (hp : Low.Fit z H b M₀)
    (hz : z ≤ n) (hb : b ≤ n) (hr : r < b) (hf : f+2*r+1 = z+H+b)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F)) (hb' : b+j ≤ 2*z) (hgap : H+b ≤ z+2*j)
    (hw : W.Monic) (hw' : W.natDegree ≤ n) (hhw : IsCoprime h W)
    (J : M F s) (hs : s < j) :
    (∑ p ∈ pairs S, ∑ D : M F r,
      ‖leftGram (level p W D J) (effective ψ p.1.val p.2.val D.val z H b f)‖) ≤
      (Fintype.card F:ℝ)^(((2*z+f+2*H+b-r+M₀:ℕ):ℝ)+100*e) := by
  rcases le_total f (2*z) with hl|hl
  · have ht := low_all ha bud hψ hp.short hz hb hr.le hf hb' hgap hw hhw J hs hl
    exact Low.absorb bud ht (low_cost bud) (by omega)
  have hrj : r < j := by omega
  let L := fun D : M F r => W / FruitG1.Selberg.content W (D.val*J.val)
  have ht (D : M F r) : L D ∈ monicDivisors W := by
    obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hw
      (content_spec hw (D.val*J.val)).1
    exact (mem_monicDivisors_iff hw.ne_zero).mpr ⟨hm,⟨_,he.symm.trans (mul_comm ..)⟩⟩
  apply le_trans (b := mixedGram ψ z H b f r S L)
  · refine sum_le_sum fun p hu => sum_le_sum fun D _ => ?_
    rw [level,ite_eq_left (small_pair ha hu hrj D)]
  obtain ⟨δ,rfl⟩ := Nat.exists_eq_add_of_le hp.short
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨x₀,rfl⟩ := Nat.exists_eq_add_of_le (by omega : δ ≤ b)
  exact fixed_bound ha hrj bud hp hz hb (by omega : k+2*r+1 = x₀) hψ ho L ht
    (bud.loss W hw.ne_zero (by omega))

end DswBreach.Overlap
end
end

/- CompositeRight -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}

open FruitG1.LeftGram
variable {G : F[X]}

lemma right_drop (ha : admissible S j h) (hr : RightBound ψ n e) (hp : p ∈ pairs S)
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hz : z ≤ n) (hsk : s ≤ k) (hk : r+2*k+1 ≤ 2*z) (hkj : k < j) (hd : h.natDegree+K = n+1)
    (D : M F r) (J : M F s) :
    ‖rightGram ψ (level p W D J) h (k-s) K‖ ≤
      (Fintype.card F:ℝ)^(drop p D)*(Fintype.card F:ℝ)^(Transfer.rightRate n z k+2*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  obtain ⟨hm,hc,hl⟩ := level_info ha hp hw hhw D J (by omega)
  have hz' := drop_le p D
  apply (hr _ _ _ _ hm hh hc hd (by omega) (by omega)).trans
  rw [← Real.rpow_natCast,← Real.rpow_add (zero_lt_one.trans hq)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  rw [Nat.cast_sub hsk]
  have h₁ : 2*(z:ℝ) ≤ (level p W D J).natDegree+(drop p D:ℝ) := by exact_mod_cast hl
  unfold Transfer.rightRate
  have hu := le_max_right (0:ℝ) (((n:ℝ)+1+3*k)/2-2*z)
  have hu₀ := le_max_left (0:ℝ) (((n:ℝ)+1+3*k)/2-2*z)
  rcases le_total (0:ℝ) (((n:ℝ)+1+3*((k:ℝ)-s))/2-(level p W D J).natDegree) with h1|h1
  · rw [max_eq_right h1]
    linarith only [hu,h₁,Nat.cast_nonneg s (α := ℝ)]
  rw [max_eq_left h1]
  linarith only [hu₀,Nat.cast_nonneg (drop p D) (α := ℝ)]

lemma right_total (ha : admissible S j h) (bud : Budget F n e B) (hr : RightBound ψ n e) (hw : W.Monic)
    (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hz : z ≤ n) (hsk : s ≤ k) (hk : r+2*k+1 ≤ 2*z) (hkj : k < j) (hd : h.natDegree+K = n+1)
    (J : M F s) :
    (∑ p ∈ pairs S, ∑ D : M F r, ‖rightGram ψ (level p W D J) h (k-s) K‖) ≤
      (Fintype.card F:ℝ)^(2*z+r)*(Fintype.card F:ℝ)^(Transfer.rightRate n z k+3*e) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by unfold q;positivity
  apply (sum_le_sum (fun p hp => sum_le_sum fun D _ =>
    right_drop ha hr hp hw hh hhw hz hsk hk hkj hd D J)).trans
  simp_rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (sum_le_card_nsmul _ _ _ fun p _ => drop_mass p r bud hz)
    (by positivity)).trans
  rw [nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pairs_card S) (by positivity)) (by positivity))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right bud.bound (by positivity)) (by positivity)) (by positivity)).trans
  change q^(2*z)*(q^e*q^r)*q^(Transfer.rightRate n z k+2*e) ≤ q^(2*z+r)*q^(Transfer.rightRate n z k+3*e)
  rw [pow_add,show Transfer.rightRate n z k+3*e = e+(Transfer.rightRate n z k+2*e) by ring,Real.rpow_add hq e (Transfer.rightRate n z k+2*e)]
  exact le_of_eq (by ring)


theorem paired (ha : admissible S j h) (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hp : Low.Fit z H b M₀) (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hw' : W.natDegree ≤ n)
    (hz : z ≤ n) (hb : b ≤ n) (hb' : b+j ≤ 2*z) (hgap : H+b ≤ z+2*j) (hrs : r+s < b) (hsk : s ≤ k)
    (hk : r+2*k+1 ≤ 2*z) (hkj : k < j) (hf : f+2*r+1 = z+H+(b-s)) (hd : h.natDegree+K = n+1)
    (heq : k-s+1+K+f+h.natDegree = 2*d) (J : M F s) :
    ‖∑ p ∈ pairs S, ∑ D : M F r, pairing ψ (level p W D J) h d (k-s)
      (effective ψ p.1.val p.2.val D.val z H (b-s) f)‖^2 ≤
      (Fintype.card F:ℝ)^(2*z+r) * (Fintype.card F:ℝ)^(Transfer.rightRate n z k+3*e) *
        (Fintype.card F:ℝ)^(((2*z+f+2*H+(b-s)-r+M₀:ℕ):ℝ)+100*e) := by
  apply (Transfer.gram_cauchy _ _ _
    (fun p D => leftGram (level p W D J)
      (effective ψ p.1.val p.2.val D.val z H (b-s) f))
    (fun p D => rightGram ψ (level p W D J) h (k-s) K)
    (fun p hu D _ => paired_bound ψ (level_info ha hu hw hhw D J (by omega)).1 hh
      (level_info ha hu hw hhw D J (by omega)).2.1 heq _)).trans
  exact mul_le_mul (right_total ha bud hr hw hh hhw hz hsk hk hkj hd J)
    (left_bound ha bud (hp.lower (Nat.sub_le b s)) hz (by omega) (by omega) hf hψ ho (by omega) (by omega)
      hw hw' hhw J (by omega)) (by positivity) (by positivity)


end DswBreach.Overlap
end
end

/- CompositeWave -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j L : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (Sector patch adjusted artificial artificial_eq column_gap shift_length patch_cost)

lemma patch_eq (hψ : ψ ≠ 1) (hw : W.Monic) (ha : admissible S j h) (hp : p ∈ pairs S) (D : M F r) (J : M F s)
    (hy : b ≤ Y) (hk : k < j) (hr : r+s < b) (hs : s ≤ k)
    (hd : d+(r+s) = 2*z+W.natDegree+Y) (hf : f+2*r+1 = z+H+(b-s)) :
    patch ψ Y H b k W h p J D =
      (moebius F J.val:ℂ)*(Fintype.card F:ℂ)^(r+k)*
        pairing ψ (level p W D J) h d (k-s) (correction ψ D.val z H (b-s) f) := by
  calc
    _ = (moebius F J.val:ℂ)*(Fintype.card F:ℂ)^(r+s)*
        artificial ψ (level p W D J) h d (k-s) z H (b-s) D := by
      rw [patch,artificial,sum_comm,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_sum,expanded ψ ha hp hw D J hy hk hr hs hd,mul_left_comm]
    _ = _ := by
      rw [artificial_eq hψ _ _ _ _ _ hf,← mul_assoc,mul_assoc (moebius F J.val:ℂ),
        ← pow_add,show r+s+(k-s) = r+k by omega]


theorem adjusted_eq (hψ : ψ ≠ 1) (hw : W.Monic) (ha : admissible S j h) (hp : p ∈ pairs S) (D : M F r) (J : M F s)
    (hy : b ≤ Y) (hk : k < j) (hr : r+s < b) (hs : s ≤ k)
    (hd : d+(r+s) = 2*z+W.natDegree+Y) (hf : f+2*r+1 = z+H+(b-s)) :
    adjusted ψ Y H b k W h p J D =
      (moebius F J.val:ℂ)*(Fintype.card F:ℂ)^(r+k)*
        pairing ψ (level p W D J) h d (k-s)
          (effective ψ p.1.val p.2.val D.val z H (b-s) f) := by
  have hv : pairing ψ (level p W D J) h d (k-s)
      (effective ψ p.1.val p.2.val D.val z H (b-s) f) =
      pairing ψ (level p W D J) h d (k-s) (weight ψ p.1.val p.2.val D.val H (b-s) f) -
      pairing ψ (level p W D J) h d (k-s) (correction ψ D.val z H (b-s) f) := by
    simp only [pairing,effective,mul_sub,sum_sub_distrib]
  rw [adjusted,patch_eq hψ hw ha hp D J hy hk hr hs hd hf,hv,mul_sub]
  congr 1
  calc
    _ = (moebius F J.val:ℂ)*(Fintype.card F:ℂ)^(r+s)*
        weightedSum ψ (level p W D J) h d (k-s) H (b-s) p.1 p.2 D := by
      rw [FruitG1.Cusp.component,weightedSum,sum_comm,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun t' _ => ?_
      rw [← mul_sum,expanded ψ ha hp hw D J hy hk hr hs hd,mul_left_comm]
    _ = _ := by
      rw [weighted_eq hψ _ _ _ _ _ _ _ hf,← mul_assoc,mul_assoc (moebius F J.val:ℂ),
        ← pow_add,show r+s+(k-s) = r+k by omega]

open DswBreach.Duplicates

def mainTerm (ψ : AddChar F ℂ) (z Y H b k : ℕ) (S : Finset (M F z)) (W h : F[X]) :=
  ∑ r ∈ range b, ∑ s ∈ range (min (k+1) (b-r)), ∑ J : M F s,
    ∑ p ∈ pairs S, ∑ D : M F r, FruitG1.Cusp.component ψ Y H b k W h p J D

def patchSum (ψ : AddChar F ℂ) (z Y H b k : ℕ) (S : Finset (M F z)) (W h : F[X]) :=
  ∑ r ∈ range b, ∑ s ∈ range (min (k+1) (b-r)), ∑ J : M F s,
    ∑ p ∈ pairs S, ∑ D : M F r, patch ψ Y H b k W h p J D

theorem patch_total (hψ : ψ ≠ 1) (hw : W.Monic) (z Y H b k : ℕ) (S : Finset (M F z)) (h : F[X]) :
    patchSum ψ z Y H b k S W h =
      total ψ z Y H b k W h (pairs S) - total ψ z Y H 0 k W h (pairs S) := by
  unfold Duplicates.total
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib (s := pairs S)]
  have hc (C : M F k) (p : M F z × M F z) :=
    column_gap hψ ((p.1.property.1.mul p.2.property.1).mul hw) h C z H b Y
  simp_rw [hc,strata_sum]
  unfold patchSum strata patch
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun J _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun D _ => sum_comm

def adjustedSum (ψ : AddChar F ℂ) (z Y H b k : ℕ) (S : Finset (M F z)) (W h : F[X]) :=
  ∑ r ∈ range b, ∑ s ∈ range (min (k+1) (b-r)), ∑ J : M F s,
    ∑ p ∈ pairs S, ∑ D : M F r, adjusted ψ Y H b k W h p J D

theorem split_main (ψ : AddChar F ℂ) (z Y H b k : ℕ) (S : Finset (M F z)) (W h : F[X]) :
    mainTerm ψ z Y H b k S W h =
      adjustedSum ψ z Y H b k S W h + patchSum ψ z Y H b k S W h := by
  simp only [adjustedSum,adjusted,sum_sub_distrib,mainTerm,patchSum,sub_add_cancel]

end DswBreach.Overlap
end
end

/- CompositeMain -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j L : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (Sector patch adjusted artificial artificial_eq column_gap shift_length patch_cost)


structure Extra (z H b k j : ℕ) : Prop where
  small : k < j
  width : b+j ≤ 2*z
  gap : H+b ≤ z+2*j
  enough : b+2*k ≤ 2*z

variable (a : Sector n z Y H c V₀ W.natDegree b k M₀ e)
variable (ha : admissible S j h) (ex : Extra z H b k j)
include a ha ex

theorem fixed (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hd : h.natDegree ≤ n) (hrs : r+s < b) (hsk : s ≤ k) (J : M F s) :
    ‖∑ p ∈ pairs S, ∑ D : M F r, adjusted ψ Y H b k W h p J D‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-202*e-s) := by
  obtain ⟨d,f,K,hd',hf,hK,heq⟩ := a.lengths hrs hsk hd
  obtain ⟨hz,_,_,hb,_,hw',_⟩ := a.sizes
  have hk := a.small
  have ⟨h₁,h₂,h₃,h₄⟩ := ex
  have hp := paired ha bud hr a.fit hψ ho hw hh hhw hw' hz hb h₂ h₃ hrs hsk (by omega) h₁ hf hK heq J
  rw [sum_congr rfl (fun p h₁ => sum_congr rfl (fun D _ =>
    adjusted_eq hψ hw ha h₁ D J a.freq ex.small hrs hsk hd' hf))]
  simp only [← mul_sum]
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hm := mul_le_of_le_one_left (show 0 ≤ (Fintype.card F:ℝ)^(r+k) by positivity)
    (norm_moebius_le_one J.val)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hm 2) hp
    (sq_nonneg _) (by positivity)).trans
    (a.power (Nat.one_lt_cast.mpr Fintype.one_lt_card) bud.unit hrs hf)


/- Sum the two degree ranges as in Cusp.main_bound. -/
theorem adjusted_bound (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n) :
    ‖adjustedSum ψ z Y H b k S W h‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-200*e) := by
  let q := (Fintype.card F:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let A := (b:ℝ)+k+2*z+Y+c-202*e
  have hsum (r : ℕ) (_ : r ∈ range b) (s : ℕ) (hs : s ∈ range (min (k+1) (b-r))) :
      ‖∑ J : M F s, ∑ p ∈ pairs S, ∑ D : M F r,
        adjusted ψ Y H b k W h p J D‖ ≤ q^A := by
    have hlt := mem_range.mp hs
    refine (sum_monic _ _ (show 0 ≤ q^(A-s) by positivity) (fun J _ =>
      fixed a ha ex bud hr hψ ho hw hh hhw hd (by omega) (by omega) J)).trans_eq ?_
    change q^s*q^(A-s) = q^A
    rw [← Real.rpow_natCast q s,← Real.rpow_add hq]
    congr 1
    ring
  have hb : (b:ℝ) ≤ q^e :=
    (Nat.cast_le.mpr a.sizes.2.2.2.1).trans bud.count
  unfold adjustedSum
  refine (sum_tame _ _ (q^e*q^A) (fun r hr => ?_)).trans ?_
  · refine (sum_tame _ _ _ (hsum r hr)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [card_range]
    exact (Nat.cast_le.mpr ((min_le_right _ _).trans (Nat.sub_le _ _))).trans hb
  · rw [card_range]
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hq,← Real.rpow_add hq]
    change q^_ = q^_
    congr 1
    unfold A
    ring

omit ha ex
lemma detected_bound (bud : Budget F n e B) (hψ : ψ ≠ 1) (hw : W.Monic)
    (hh : h ≠ 0) (hd : h.natDegree ≤ n) {b' : ℕ} (hb' : b' ≤ b) :
    ‖Duplicates.total ψ z Y H b' k W h (pairs S)‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-200*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  obtain ⟨σ,h₁,h₂,h₃⟩ := shift_length a bud.unit
  have hh₁ := a.dual
  have hz := a.short
  have hd₀ := a.sizes
  let v := V₀+b-b'
  have hv : v+b' = V₀+b := by unfold v;omega
  have h₄ : k+b'+(v+2*z+Y-σ)+σ = k+b+V₀+2*z+Y := by omega
  apply le_trans (Duplicates.average_bound (v := v) (d := z+W.natDegree+Y-H)
    (pairs S) hw (by omega) (by omega) (by omega) (by omega) hh bud.loss (by omega)
    hψ (by omega) h₂)
  apply le_trans (mul_le_mul_of_nonneg_right (patch_cost bud) (by positivity))
  rw [← Real.rpow_natCast _ (k+b'+(v+2*z+Y-σ)),← Real.rpow_add (zero_lt_one.trans hq)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  have h5 : ((k+b'+(v+2*z+Y-σ):ℕ):ℝ)+σ = (k:ℝ)+b+V₀+2*z+Y := by exact_mod_cast h₄
  linarith only [h5,h₃,bud.unit]

include ha ex in
theorem main_bound (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n) :
    ‖mainTerm ψ z Y H b k S W h‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-198*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  let q : ℝ := Fintype.card F
  let m := (b:ℝ)+k+2*z+Y+c-200*e
  rw [split_main,patch_total hψ hw]
  apply le_trans (norm_add_le ..)
  apply le_trans (add_le_add (adjusted_bound a ha ex bud hr hψ ho hw hh hhw hd)
    ((norm_sub_le ..).trans (add_le_add (detected_bound (S := S) a bud hψ hw hh hd le_rfl)
      (detected_bound (S := S) a bud hψ hw hh hd (Nat.zero_le _)))))
  change q^m+(q^m+q^m) ≤ _
  rw [show q^m+(q^m+q^m) = 3*q^m by ring]
  apply le_trans (mul_le_mul_of_nonneg_right bud.constant (by unfold q;positivity))
  unfold q
  rw [← Real.rpow_add (zero_lt_one.trans hq)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  unfold m
  linarith only [bud.unit]


end DswBreach.Overlap
end
end

/- CompositeZero -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j L : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (Sector patch adjusted artificial artificial_eq column_gap shift_length patch_cost)


/- Ramanujan sum argument after xiao-qiu-qiu, with a multiplier in the
   ideal generated by the modulus and the frequency. -/
open Conjectures.Goldbach.DswProp26Analytic
variable {Q G Δ : F[X]}

theorem zero_majorant (hψ : ψ ≠ 1) (hQ : Q.Monic) (hW : W.Monic)
    (hh : h ≠ 0) (hd : Δ ≠ 0) (hc : IsCoprime h Q) (hg : G.Monic) (ha : ∃ u v, G=u*Δ+v*Q) :
    ‖determinant ψ (Q*W) h Δ 0‖ ≤
      ∑ D ∈ monicDivisors h, ∑ E ∈ monicDivisors Δ,
        if D*E ∣ W*G then (Fintype.card F:ℝ)^(D*E).natDegree else 0 := by
  have _ := hg
  have hm := hQ.mul hW
  rw [determinant_swap,determinant_expand hm hψ]
  apply (norm_sum_le _ _).trans
  let S := (monicDivisors (Q*W)).filter fun D => D ∣ h ∧ D ∣ (0:F[X])
  refine le_trans (b := ∑ D ∈ S, ∑ E ∈ monicDivisors Δ,
    if D*E ∣ W*G then (Fintype.card F:ℝ)^(D*E).natDegree else 0) ?_ ?_
  · refine sum_le_sum fun D hD => ?_
    obtain ⟨hmD,hhD,_⟩ := mem_filter.mp hD
    have hdm := ((mem_monicDivisors_iff hm.ne_zero).mp hmD).1
    have hr := (div_monic_of_mem_monicDivisors hm hmD).1
    have he := (div_monic_of_mem_monicDivisors hm hmD).2.1
    let N : M F (Q*W/D).natDegree := ⟨_,hr,rfl⟩
    have hl : polyKloostermanSum ψ (Q*W/D) Δ 0 = ramanujanSum ψ N Δ := by
      unfold polyKloostermanSum ramanujanSum
      refine sum_congr rfl fun x _ => ?_
      rw [zero_mul,add_zero,mul_comm Δ]
    rw [EuclideanDomain.zero_div,zero_mul,hl,norm_mul,norm_pow,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_ramanujanSum_le_sum_divisors ψ hψ N Δ)
      (by positivity : 0 ≤ (Fintype.card F:ℝ)^D.natDegree)).trans
    rw [mul_sum,← sum_filter]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show ((monicDivisors N.val).filter (fun E => E ∣ Δ)) ⊆
        (monicDivisors Δ).filter (fun E => D*E ∣ W*G) from ?_)
      (fun _ _ _ => by positivity)) ?_
    · intro E hE
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hE
      obtain ⟨hem,heN⟩ := (mem_monicDivisors_iff hr.ne_zero).mp h₁
      have hde : D*E ∣ D*(Q*W/D) := mul_dvd_mul_left D heN
      rw [he] at hde
      have hdw := (hc.of_isCoprime_of_dvd_left hhD).dvd_of_dvd_mul_left
        ((dvd_mul_right D E).trans hde)
      refine mem_filter.mpr ⟨(mem_monicDivisors_iff hd).mpr ⟨hem,h₂⟩,?_⟩
      obtain ⟨u,v,hu⟩ := ha
      rw [hu,show W*(u*Δ+v*Q) = u*(W*Δ)+v*(Q*W) by ring]
      exact dvd_add (dvd_mul_of_dvd_right (mul_dvd_mul hdw h₂) _) (dvd_mul_of_dvd_right hde _)
    · refine sum_le_sum fun E hE => le_of_eq ?_
      have hem := ((mem_monicDivisors_iff hd).mp (mem_filter.mp hE).1).1
      rw [hdm.natDegree_mul hem,pow_add]
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro D hD
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hD
    exact (mem_monicDivisors_iff hh).mpr
      ⟨((mem_monicDivisors_iff hm.ne_zero).mp h₁).1,h₂⟩

theorem zero_line (hψ : ψ ≠ 1) (hQ : Q.Monic) (hW : W.Monic)
    (hh : h ≠ 0) (hd : Δ ≠ 0) (hc : IsCoprime h Q) (hg : G.Monic) (ha : ∃ u v, G=u*Δ+v*Q) (Y : ℕ) :
    ‖∑ U : M F Y, determinant ψ (Q*W*U.val) h Δ 0‖ ≤
      ((monicDivisors h).card:ℝ) * ((monicDivisors Δ).card:ℝ) *
        (Fintype.card F:ℝ)^(Y+(W*G).natDegree) := by
  apply (norm_sum_le _ _).trans
  simp_rw [mul_assoc Q W,mul_comm W]
  apply (sum_le_sum (fun U _ => zero_majorant hψ hQ (U.2.1.mul hW) hh hd hc hg ha)).trans
  simp_rw [mul_assoc _ W G]
  rw [sum_comm]
  have hb (D : F[X]) (hD : D ∈ monicDivisors h) :
      (∑ U : M F Y, ∑ E ∈ monicDivisors Δ,
        if D*E ∣ U.val*(W*G) then (Fintype.card F:ℝ)^(D*E).natDegree else 0) ≤
      ((monicDivisors Δ).card:ℝ) * (Fintype.card F:ℝ)^(Y+(W*G).natDegree) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun E he => FruitG1.ZeroB.weighted_multiples _ (hW.mul hg)
      (((mem_monicDivisors_iff hh).mp hD).1.mul ((mem_monicDivisors_iff hd).mp he).1)
  apply (sum_le_sum hb).trans_eq
  rw [sum_const,nsmul_eq_mul,mul_assoc,mul_comm G W]

def weightFactor (P t : F[X]) := FruitG1.Selberg.content P t

omit [Fintype F] in
lemma factor_combination {P R t t' : F[X]} (hp : P.Monic) (hr : R.Monic)
    (hc : IsCoprime P R) :
    ∃ u v, weightFactor P t * weightFactor R t' = u * delta P R t t' + v * (P*R) := by
  obtain ⟨a,b,hab⟩ := hc
  obtain ⟨_,_,e,f,h₁⟩ := content_spec hp t
  obtain ⟨_,_,g,l,h₂⟩ := content_spec hr t'
  have h₃ : weightFactor P t = (e*b)*delta P R t t'+(f+e*(t*a+b*t'))*P := by
    rw [weightFactor,h₁,delta]
    linear_combination -e*t*hab
  have h₄ : weightFactor R t' = (-g*a)*delta P R t t'+(l+g*(t'*b+a*t))*R := by
    rw [weightFactor,h₂,delta]
    linear_combination -g*t'*hab
  rw [h₃,h₄]
  exact ⟨e*b*((-g*a)*delta P R t t'+(l+g*(t'*b+a*t))*R)+(f+e*(t*a+b*t'))*P*(-g*a),
    (f+e*(t*a+b*t'))*(l+g*(t'*b+a*t)),by ring⟩


def fee (Q t : F[X]) : ℝ := (Fintype.card F:ℝ)^(weightFactor Q t).natDegree

lemma fee_mass (bud : Budget F n e B) (hq : Q.Monic) (hd : Q.natDegree ≤ n) (H : ℕ) :
    (∑ t ∈ frequencies F H, fee Q t.val) ≤
      (Fintype.card F:ℝ)^e*(Fintype.card F:ℝ)^H := by
  let q := (Fintype.card F:ℝ)
  let f := fun (t : V F H) (G : F[X]) => if G ∣ t.val then q^G.natDegree else 0
  apply le_trans (b := ∑ t ∈ frequencies F H, ∑ G ∈ monicDivisors Q, f t G)
  · refine sum_le_sum fun t _ => ?_
    obtain ⟨ha,hd,_⟩ := content_spec hq t.val
    apply le_trans _ (single_le_sum (f := f t)
      (fun G _ => by dsimp [f,q];split <;> positivity) ha)
    exact le_of_eq (ite_eq_left hd).symm
  rw [sum_comm]
  apply (sum_le_card_nsmul _ _ (q^H) ?_).trans
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (divisors bud hq.ne_zero (by omega)) (by positivity)
  intro G hG
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact multiples_card ((mem_monicDivisors_iff hq.ne_zero).mp hG).1.ne_zero le_rfl H

lemma zero_cost (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0)
    (bud : Budget F n e B) (hd : h.natDegree ≤ n)
    (hz : z ≤ n) (ht : H ≤ z) (Y : ℕ) (ha : admissible S j h)
    (hp : p ∈ pairs S) (t : V F H) (hx : t ∈ frequencies F H) (t' : V F H) :
    ‖signs ψ t t' * ∑ U : M F Y, determinant ψ (p.1.val*p.2.val*W*U.val)
      h (delta p.1.val p.2.val t.val t'.val) 0‖ ≤
      ((Fintype.card F:ℝ)^e*(Fintype.card F:ℝ)^e*(Fintype.card F:ℝ)^(Y+W.natDegree)) *
        (fee p.1.val t.val * fee p.2.val t'.val) := by
  have hn := delta_short (t := t) (t' := t') (unit_pair hp) ht (mem_filter.mp hx).2
  have hl : (delta p.1.val p.2.val t.val t'.val).natDegree < H+z :=
    det_degree (P := p.1) (R := p.2) (t,t') hn
  have hc := ((factors ha hp).1.1.mul_left (factors ha hp).2.1).symm
  have hm (P : M F z) (t : F[X]) : (weightFactor P.val t).Monic :=
    ((mem_monicDivisors_iff P.property.1.ne_zero).mp (content_spec P.property.1 t).1).1
  rw [norm_mul,norm_signs,one_mul]
  apply (zero_line hψ (p.1.2.1.mul p.2.2.1) hw hh hn hc
    ((hm p.1 t.val).mul (hm p.2 t'.val))
    (factor_combination p.1.2.1 p.2.2.1 (unit_pair hp)) Y).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (divisors bud hh (by omega))
    (divisors bud hn (by omega)) (by positivity) (by positivity)) (by positivity)).trans_eq
  rw [hw.natDegree_mul ((hm _ _).mul (hm _ _)),(hm _ _).natDegree_mul (hm _ _)]
  simp only [fee,pow_add]
  ring

end DswBreach.Overlap
end
end

/- CompositeCentral -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j L : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (Sector patch adjusted artificial artificial_eq column_gap shift_length patch_cost)


/- Frequency split and commuting the sums adapted from the
   CommonEnergy and Cusp expansions by xiao-qiu-qiu. -/
def central (ψ : AddChar F ℂ) (z Y H : ℕ) (S : Finset (M F z)) (W h : F[X]) : ℂ :=
  ∑ p ∈ pairs S, ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
    signs ψ t t' * ∑ U : M F Y, determinant ψ (p.1.val*p.2.val*W*U.val)
      h (delta p.1.val p.2.val t.val t'.val) 0

def off (ψ : AddChar F ℂ) (z Y H b : ℕ) (S : Finset (M F z)) (W h : F[X]) {k : ℕ} (C : M F k) : ℂ :=
  ∑ p ∈ pairs S, ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
    signs ψ t t' * ∑ ξ : V F b, ∑ U : M F Y,
      determinant ψ (p.1.val*p.2.val*W*U.val) h
        (delta p.1.val p.2.val t.val t'.val) (C.val * ξ.val)

theorem average_off (hψ : ψ ≠ 1) (hw : W.Monic) (z Y H b k : ℕ) (S : Finset (M F z)) (h : F[X]) :
    (∑ C : M F k, off ψ z Y H b S W h C) =
      (Fintype.card F:ℂ)^k * central ψ z Y H S W h + mainTerm ψ z Y H b k S W h := by
  have hp (p : M F z × M F z) := (p.1.2.1.mul p.2.2.1).mul hw
  unfold off
  have expand (p : M F z × M F z) (a : F[X]) (C : M F k) :=
    split_column hψ (hp p) h a b Y C
  simp_rw [expand,mul_add,sum_add_distrib]
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow]
  congr 1
  rw [sum_comm (s := (univ : Finset (M F k)))]
  simp_rw [mul_strata,strata_sum]
  unfold strata mainTerm
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun J _ => ?_
  rw [sum_comm]
  rfl

open FruitG1.CommonEnergy (cross cross_complete commute_two)
lemma sum_cross (ha : admissible S j h) (hw : W.Monic) (hψ : ψ ≠ 1)
    (hkz : k < j) {Y : ℕ} (hb : b+L = 2*z+Y+W.natDegree)
    (C : M F k) (H : ℕ) :
    (∑ U : M F Y, ∑ p ∈ pairs S,
       cross ψ H L p.1.val p.2.val (U.val*W) C.val h) =
      ((Fintype.card F:ℂ)^b)⁻¹ * off ψ z Y H b S W h C := by
  rw [sum_comm,off,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := factors ha hp
  have he (U : M F Y) :
      cross ψ H L p.1.val p.2.val (U.val*W) C.val h =
        ((Fintype.card F:ℂ)^b)⁻¹ *
        ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
          ∑ ξ : V F b, determinant ψ (p.1.val*p.2.val*W*U.val) h
            (delta p.1.val p.2.val t.val t'.val) (C.val*ξ.val) := by
    have hd : b+L = (p.1.val*p.2.val*(U.val*W)).natDegree := by
      rw [(p.1.property.1.mul p.2.property.1).natDegree_mul (U.property.1.mul hw),
        p.1.property.1.natDegree_mul p.2.property.1,U.property.1.natDegree_mul hw,
        p.1.property.2,p.2.property.2,U.property.2]
      omega
    rw [cross_complete p.1.property.1 p.2.property.1 (U.property.1.mul hw)
      (small_unit h₁ hkz C) (small_unit h₂ hkz C)
      h₁.1 h₂.1 hψ hd]
    rw [mul_comm U.val W,← mul_assoc _ W U.val]
  simp_rw [he]
  rw [← mul_sum]
  congr 1
  rw [commute_two]
  refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  rw [← mul_sum,sum_comm]

theorem central_bound (ha : admissible S j h)
    (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0) (bud : Budget F n e B)
    (hd : h.natDegree ≤ n) (hz : z ≤ n) (ht : H ≤ z) (Y : ℕ) :
    ‖central ψ z Y H S W h‖ ≤ (Fintype.card F:ℝ)^
      (2*(z:ℝ)+2*H+Y+W.natDegree+4*e) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let K := q^e*q^e*q^(Y+W.natDegree)
  have hK : 0 ≤ K := by unfold K; positivity
  unfold central
  apply (sum_tame _ _ (K*((q^e*q^H)*(q^e*q^H))) ?_).trans
  · apply (mul_le_mul_of_nonneg_right (pairs_card S) (by positivity)).trans_eq
    change q^(2*z)*((q^e*q^e*q^(Y+W.natDegree))*((q^e*q^H)*(q^e*q^H))) = q^_
    rw [← Real.rpow_natCast q (2*z),← Real.rpow_natCast q H,
      ← Real.rpow_natCast q (Y+W.natDegree)]
    simp only [← Real.rpow_add hq]
    congr 1
    push_cast
    ring
  intro p hp
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun t hx => (norm_sum_le ..).trans (sum_le_sum fun t' _ =>
    zero_cost hψ hw hh bud hd hz ht Y ha hp t hx t')).trans
  simp only [← mul_sum,← sum_mul]
  apply mul_le_mul_of_nonneg_left _ hK
  exact mul_le_mul (fee_mass bud p.1.property.1 (by rw [p.1.property.2];omega) H)
    (fee_mass bud p.2.property.1 (by rw [p.2.property.2];omega) H)
    (sum_nonneg fun _ _ => by unfold fee;positivity) (by positivity)

end DswBreach.Overlap
end
end

/- CompositeLift -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j L : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (Sector patch adjusted artificial artificial_eq column_gap shift_length patch_cost)

open FruitG1.CommonEnergy


/- Column lift after CommonEnergy by xiao-qiu-qiu. -/
def response (ψ : AddChar F ℂ) (z H : ℕ) (S : Finset (M F z)) (W h U B : F[X]) : ℂ :=
  ∑ P ∈ S, column ψ H h (P.val*U*W) B

def energy (ψ : AddChar F ℂ) (z Y H V₀ : ℕ) (S : Finset (M F z)) (W h : F[X]) : ℝ :=
  ∑ U ∈ (univ : Finset (M F Y)).filter (fun U => IsCoprime U.val (h*W)),
    ∑ B : M F V₀, ‖response ψ z H S W h U.val B.val‖^2

def point (ψ : AddChar F ℂ) (z H : ℕ) (S : Finset (M F z)) (D B h : F[X]) : ℝ :=
  ∑ a ∈ solutions D B h, ‖∑ P ∈ S, FruitG1.CommonEnergy.entry ψ H P.val D B h a.val‖^2

lemma point_le (haS : admissible S j h) {D : F[X]} (hd : D.Monic) (ψ : AddChar F ℂ) (H : ℕ) (B : F[X]) :
    ‖∑ P ∈ S, column ψ H h (P.val*D) B‖^2 ≤ point ψ z H S D B h := by
  by_cases hu : IsCoprime B D
  · let a := rep hd (h*polyModInv D B)
    have ha : a ∈ solutions D B h :=
      mem_filter.mpr ⟨mem_univ _,(solve_linear hu _ _).mpr (rep_mod hd _)⟩
    have he (P : M F z) (hp : P ∈ S) :=
      entry_column P.property.1 hd (haS P hp).1 hu ψ H
    unfold point
    rw [← sum_congr rfl he]
    exact single_le_sum (f := fun x : V F D.natDegree =>
      ‖∑ P ∈ S, FruitG1.CommonEnergy.entry ψ H P.val D B h x.val‖^2) (fun _ _ => sq_nonneg _) ha
  · have he (P : M F z) : ¬ IsCoprime B (P.val*D) :=
      fun hc => hu (IsCoprime.mul_right_iff.mp hc).2
    simp only [column,he,ite_false,sum_const_zero,norm_zero,show (0:ℝ)^2 = 0 by norm_num,point]
    exact sum_nonneg fun _ _ => sq_nonneg _


def enlarged (ψ : AddChar F ℂ) (z H : ℕ) (S : Finset (M F z)) (D C X h : F[X]) : ℝ :=
  ∑ a ∈ solutions D C X, ∑ u ∈ solutions D a.val h,
    ‖∑ P ∈ S, weighted ψ H P.val D C X h a.val u.val‖^2


lemma enlarge_point (haS : admissible S j h) {D : F[X]} (hd : D.Monic) (hkz : k < j)
    (ψ : AddChar F ℂ) (H : ℕ) (B : F[X]) (C : M F k) :
    point ψ z H S D B h ≤ enlarged ψ z H S D C.val (B*C.val) h := by
  let a := rep hd B
  have ha : D ∣ B-a.val := dvd_sub_comm.mp (rep_mod hd B)
  have hb : a ∈ solutions D C.val (B*C.val) :=
    mem_filter.mpr ⟨mem_univ _,by rw [← sub_mul]; exact dvd_mul_of_dvd_left (rep_mod hd B) _⟩
  unfold enlarged
  refine le_trans ?_ (single_le_sum (f := fun x : V F D.natDegree =>
    ∑ u ∈ solutions D x.val h, ‖∑ P ∈ S,
      weighted ψ H P.val D C.val (B*C.val) h x.val u.val‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hb)
  rw [← solutions_congr ha]
  apply le_of_eq
  unfold point
  refine sum_congr rfl fun u _ => ?_
  have he (P : M F z) (hp : P ∈ S) :=
    FruitG1.CommonEnergy.weighted_eq P.property.1 hd (small_unit (haS P hp) hkz C)
      (show P.val*D ∣ B*C.val-B*C.val by rw [sub_self]; exact dvd_zero _) ha ψ H h u.val
  rw [sum_congr rfl he]

lemma expand_energy (haS : admissible S j h) (hw : W.Monic) {v g k : ℕ} (hg : k < g)
    (hkz : k < j) (ψ : AddChar F ℂ) (Y H : ℕ) (C : M F k) :
    energy ψ z Y H v S W h ≤
      ∑ U : M F Y, ∑ X : V F (v+g), enlarged ψ z H S (U.val*W) C.val X.val h := by
  let lift : M F v → V F (v+g) := fun B => ⟨B.val*C.val,mem_degreeLT.mpr (by
    rw [degree_eq_natDegree (B.property.1.mul C.property.1).ne_zero,
      B.property.1.natDegree_mul C.property.1,B.property.2,C.property.2,Nat.cast_lt]
    omega)⟩
  have hinj : Function.Injective lift := fun _ _ he =>
    Subtype.ext (mul_right_cancel₀ C.property.1.ne_zero
      (congrArg (fun B : V F (v+g) => B.val) he))
  have hn (U : M F Y) (X : V F (v+g)) :
      0 ≤ enlarged ψ z H S (U.val*W) C.val X.val h :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold energy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ
    ((univ : Finset (M F Y)).filter (fun U => IsCoprime U.val (h*W))))
    (fun U _ _ => sum_nonneg fun X _ => hn U X))
  refine sum_le_sum fun U _ => ?_
  have he := sum_le_sum_of_subset_of_nonneg
    (f := fun X : V F (v+g) => enlarged ψ z H S (U.val*W) C.val X.val h)
    (subset_univ (univ.image lift)) (fun X _ _ => hn U X)
  rw [sum_image hinj.injOn] at he
  refine le_trans (sum_le_sum fun B _ => ?_) he
  simp only [response,mul_assoc _ _ W]
  exact (point_le haS (U.property.1.mul hw) ψ H B.val).trans
    (enlarge_point haS (U.property.1.mul hw) hkz ψ H B.val C)

end DswBreach.Overlap
end
end

/- CompositeSplit -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j L : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (Sector patch adjusted artificial artificial_eq column_gap shift_length patch_cost)

open FruitG1.CommonEnergy


omit [Fintype F] in
lemma split_pairs (S : Finset (M F z)) (g : M F z → ℂ) :
    ‖∑ P ∈ S, g P‖^2 ≤ shared S (fun P R => ‖g P‖*‖g R‖) +
      (∑ p ∈ pairs S, g p.1 * conj (g p.2)).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
  simp only [map_sum,sum_mul,mul_sum,pairs,sum_filter,sum_product,shared,adjacent,Complex.re_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun P hp => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun R hr => ?_
  by_cases he : IsCoprime P.val R.val
  · simp [he]; exact le_of_eq (by ring)
  simp only [he,not_false_eq_true,ite_false,ite_true,Complex.zero_re,add_zero]
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,RCLike.norm_conj,mul_comm])

lemma separate (ψ : AddChar F ℂ) (S : Finset (M F z)) (H L : ℕ) (N C h : F[X]) :
    (∑ X : V F L, enlarged ψ z H S N C X.val h) ≤
      closePart ψ H L S N C h +
      (∑ p ∈ pairs S, cross ψ H L p.1.val p.2.val N C h).re := by
  unfold enlarged
  apply (sum_le_sum fun X _ => sum_le_sum fun a _ => sum_le_sum fun u _ =>
    split_pairs S (fun P => weighted ψ H P.val N C X.val h a.val u.val)).trans_eq
  simp only [sum_add_distrib,← Complex.re_sum]
  congr 1
  unfold cross
  simp_rw [sum_comm (t := pairs S)]

theorem diagonal (ha : admissible S j h) (hw : W.Monic) (hψ : ψ ≠ 1) (bud : Budget F n e B)
    (hH : 0 < H) (hz : H < z) (hk : k < j) (hL : z+H ≤ L) (hje : z ≤ j+H)
    (hv : z+Y+W.natDegree ≤ L+H) (hn : L+z+Y+W.natDegree ≤ 20*n)
    (hd : k+h.natDegree ≤ 20*n) (hh : h ≠ 0) :
    (∑ C : M F k, ∑ U : M F Y, closePart ψ H L S (U.val*W) C.val h) ≤
      overhead B * (Fintype.card F:ℝ)^(k+(z+Y+L+H)) := by
  rw [sum_comm]
  have he (U : M F Y) : (U.val*W).natDegree = Y+W.natDegree := by
    rw [U.property.1.natDegree_mul hw,U.property.2]
  apply (sum_le_sum fun U _ => shared_energy (U.property.1.mul hw) ha hk hψ hH hz
    (by rw [he];omega) hL hje bud (by rw [he];omega) hd hh).trans_eq
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,mul_left_comm,← pow_add]
  congr 2
  omega

theorem energy_bound {v : ℕ} (ha : admissible S j h) (hw : W.Monic) (hψ : ψ ≠ 1) (bud : Budget F n e B)
    (hH : 0 < H) (hz : H < z) (hkz : k < j) (hL : z+H ≤ v+(k+1))
    (hv : z+Y+W.natDegree ≤ v+(k+1)+H) (hn : v+(k+1)+z+Y+W.natDegree ≤ 20*n)
    (hb : b+v+(k+1) = 2*z+Y+W.natDegree) (hje : z ≤ j+H)
    (hd : k+h.natDegree ≤ 20*n) (hh : h ≠ 0) :
    (Fintype.card F:ℝ)^k * energy ψ z Y H v S W h ≤
      overhead B * (Fintype.card F:ℝ)^(k+(z+Y+(v+(k+1))+H)) +
      ((Fintype.card F:ℝ)^b)⁻¹ *
        ((Fintype.card F:ℝ)^k * ‖central ψ z Y H S W h‖ + ‖mainTerm ψ z Y H b k S W h‖) := by
  have hs := sum_le_sum (s := univ) (fun C (_ : C ∈ (univ : Finset (M F k))) =>
    expand_energy (v := v) ha hw (show k < k+1 by omega) hkz ψ Y H C)
  replace hs := hs.trans (sum_le_sum fun C _ => sum_le_sum fun U _ =>
    separate ψ S H (v+(k+1)) (U.val*W) C.val h)
  simp_rw [sum_add_distrib,
    ← Complex.re_sum, sum_cross ha hw hψ hkz (L := v+(k+1))
      (by omega : b+(v+(k+1)) = 2*z+Y+W.natDegree)] at hs
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow] at hs
  apply hs.trans
  apply add_le_add (diagonal ha hw hψ bud hH hz hkz hL hje hv hn hd hh)
  rw [← mul_sum,average_off hψ hw,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Complex.re_le_norm _).trans
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]

end DswBreach.Overlap
end
end

/- CompositeEnergy -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j L : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (Sector patch adjusted artificial artificial_eq column_gap shift_length patch_cost)


open DswBreach.Transfer (outer)
variable (a : Sector n z Y H c V₀ W.natDegree b k M₀ e)

/- The positive summation and the lift below follow Cusp.Wide and Smooth in the earlier
   DswBreachCut worktree, using the revised diagonal in ShortProduct. -/
lemma absorb_positive {z Y H V c w e b k q E D Z M : ℝ}
    (hdiag : z+Y+(V+(k+1))+H+1000*e ≤ 2*z+Y+c)
    (hzero : 2*z+2*H+Y+w+1000*e ≤ b+2*z+Y+c) (he : 1 ≤ e)
    (hq : 1 < q) (h₃ : 3 ≤ q^e) (hd : D ≤ q^(94*e))
    (hz : Z ≤ q^(2*z+2*H+Y+w+4*e)) (hm : M ≤ q^(b+k+2*z+Y+c-198*e))
    (h : q^k*E ≤ q^k*(D*q^(z+Y+(V+(k+1))+H)) + (q^b)⁻¹ * (q^k*Z+M)) :
    E ≤ q^(2*z+Y+c-2*e) := by
  have hp := zero_lt_one.trans hq
  let t := k+2*z+Y+c-3*e
  have h₁ : q^k*(D*q^(z+Y+(V+(k+1))+H)) ≤ q^t := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
      (by positivity)).trans
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hdiag,he]
  have h₂ : (q^b)⁻¹*(q^k*Z) ≤ q^t := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity))
      (by positivity)).trans
    rw [← Real.rpow_neg hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hzero,he]
  have h₄ : (q^b)⁻¹*M ≤ q^t := by
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    rw [← Real.rpow_neg hp.le,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [he]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp k)
  apply h.trans
  rw [mul_add (q^b)⁻¹]
  apply (add_le_add h₁ (add_le_add h₂ h₄)).trans
  rw [show q^t+(q^t+q^t) = 3*q^t by ring]
  apply (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ q^t)).trans_eq
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  unfold t
  ring

include a in
theorem energy_estimate (ha : admissible S j h) (ex : Extra z H b k j)
    (hje : z ≤ j+H) (hL : z+H ≤ V₀+(k+1)) (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n) :
    energy ψ z Y H V₀ S W h ≤ (Fintype.card F:ℝ)^(2*(z:ℝ)+Y+c-2*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hD : overhead B ≤ (Fintype.card F:ℝ)^(94*e) := by
    let A := (Fintype.card F:ℝ)^e
    have h₁ := Low.Cap.num3 bud.constant (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
    have h₃ := Low.Cap.num3 bud.constant (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    have h₈ := Low.Cap.num3 bud.constant (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
    have hB := Low.Cap.small bud.constant (by positivity) bud.bound
    have hv := (h₃.prod (hB.power 2)).plus ((h₈.prod (hB.power 2)).prod (h₁.plus hB))
    rw [mul_comm 94,← show ((94:ℕ):ℝ) = 94 by norm_num,Real.rpow_mul_natCast (by positivity)]
    exact hv.raise (by decide)
  refine absorb_positive a.diagonal a.zero bud.unit hq bud.constant hD
    (central_bound ha hψ hw hh bud hd a.sizes.1 a.short.le Y)
    (main_bound a ha ex bud hr hψ ho hw hh hhw hd) ?_
  have hs := a.sizes
  have hm := a.dual
  have hl := a.low
  have hk := a.small
  have ht := energy_bound ha hw hψ bud a.pos a.short ex.small
    hL (by omega) (by omega) (show b+V₀+(k+1) = 2*z+Y+W.natDegree by omega) hje (by omega) hh
  rw [pow_add _ k,mul_left_comm] at ht
  simpa only [Real.rpow_natCast,← Nat.cast_one (R := ℝ),← Nat.cast_add] using ht

theorem lift_energy (ψ : AddChar F ℂ) (z Y H c : ℕ) (S : Finset (M F z)) {W T h : F[X]} (hm : T.Monic)
    (g : M F Y × M F c → ℂ) (hg : ∀ i ∈ outer Y c W h, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ outer Y c W h, g i * response ψ z H S W h i.1.val (T*i.2.val)‖^2 ≤
      (Fintype.card F:ℝ)^(Y+c) * energy ψ z Y H (T.natDegree+c) S W h := by
  apply (weighted_cauchy _ _ _ hg).trans
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [outer,card_product,card_univ,card_M,Nat.cast_mul,Nat.cast_pow,pow_add]
    have ht := card_le_univ (univ.filter (fun U : M F Y => IsCoprime U.val (h*W)))
    rw [card_M] at ht
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  · rw [outer,energy,sum_product]
    exact sum_le_sum fun U _ => sum_monic_expand (c := c) hm
      (fun x => ‖response ψ z H S W h U.val x‖^2) (fun _ => sq_nonneg _)


theorem amplitude_estimate {T : F[X]}
    (ha : Sector n z Y H c (T.natDegree+c) W.natDegree b k M₀ e)
    (hs : admissible S j h) (ex : Extra z H b k j)
    (hje : z ≤ j+H) (hL : z+H ≤ T.natDegree+c+(k+1)) (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n)
    (ht : T.Monic) (g : M F Y × M F c → ℂ) (hg : ∀ i ∈ outer Y c W h, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ outer Y c W h, g i * response ψ z H S W h i.1.val (T*i.2.val)‖ ≤
      (Fintype.card F:ℝ)^(-e) * (Fintype.card F:ℝ)^(z+Y+c) := by
  have hv := energy_estimate ha hs ex hje hL bud hr hψ ho hw hh hhw hd
  have hp : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_sq_le_sq _ (by positivity)
  apply (lift_energy ψ z Y H c S ht g hg).trans
  apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq
  rw [← Real.rpow_natCast _ (Y+c),← Real.rpow_natCast _ (z+Y+c),← Real.rpow_add hp,
    ← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
  congr 1
  push_cast
  ring

end DswBreach.Overlap
end
end

/- CompositeProgression -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j L : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (Sector patch adjusted artificial artificial_eq column_gap shift_length patch_cost)


open Filter Zone
open DswBreach.Transfer (outer)
variable {u v E w : ℕ}

def threshold (n v E : ℕ) := n-2*v-10000*E

theorem choose (a : Slot n u v z Y H c w E) :
    ∃ b k M, Raw n z Y H c (n-v) w b k M E ∧
      Extra z H b k (threshold n v E) ∧ z ≤ threshold n v E+H ∧ z+H ≤ n-v+(k+1) := by
  obtain ⟨t,g,δ,hu,hv,hz,hA⟩ := a.span
  have hr := a.right
  obtain ⟨b,hb⟩ := raw_of_lengths (c := c) hu hv hz hA (width δ g) (target hA (width δ g)) a.left
    a.phase (by omega) (by omega)
  refine ⟨b,_,_,hb,?_⟩
  have h1 := hA.span
  have h2 := hA.room
  have h3 := hA.lower
  have h4 := hA.upper
  have h5 := hA.high
  have h6 := hA.low
  have h7 := (width δ g).small
  have h8 := hA.gap
  have h9 := hA.pos
  have h10 := hb.dual
  have h11 := a.phase
  have h12 := a.left
  have h13 := a.scale
  unfold threshold
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> omega

/- Centered count in the conventions of the earlier DswBreachCut.SmoothCount. -/
def centered (z H d : ℕ) (S : Finset (M F z)) (W h U B : F[X]) : ℂ :=
  ∑ P ∈ S,
    ((Fintype.card F:ℂ)^H *
      (∑ E : M F d, if P.val*U*W ∣ B*E.val-h then (1:ℂ) else 0) -
      if IsCoprime B (P.val*U*W) then (1:ℂ) else 0)

lemma centered_eq (ha : admissible S j h) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hf : 0 < H)
    (hm : W.Monic) (hw : IsCoprime h W) (hd : z+Y+W.natDegree = d+H)
    (U : M F Y) (hu : IsCoprime U.val (h*W)) (B : F[X]) :
    centered z H d S W h U.val B = response ψ z H S W h U.val B := by
  apply sum_congr rfl
  intro P hP
  have hp : IsCoprime P.val h := (ha P hP).1
  have hu' := (IsCoprime.mul_right_iff.mp hu).1
  have hq := P.property.1.mul U.property.1
  have hn : (P.val*U.val*W).natDegree = d+H := by
    rw [hq.natDegree_mul hm,P.property.1.natDegree_mul U.property.1,P.property.2,U.property.2,hd]
  exact sub_eq_iff_eq_add'.mpr
    (column_complete hf hψ (hq.mul hm) hn ((hp.symm.mul_right hu'.symm).mul_right hw) B)

theorem progression (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v z Y H c E : ℕ} {W T h : F[X]} {S : Finset (M F z)},
      admissible S (threshold n v E) h →
      Slot n u v z Y H c W.natDegree E →
      η*n ≤ E → T.natDegree+c = n-v →
      T.Monic → W.Monic → h ≠ 0 → IsCoprime h W → h.natDegree ≤ n →
      ∀ g : M F Y × M F c → ℂ, (∀ i ∈ outer Y c W h, ‖g i‖ ≤ 1) →
        ‖∑ i ∈ outer Y c W h, g i * centered z H v S W h i.1.val (T*i.2.val)‖ ≤
          (Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(z+Y+c) := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let ψ := AddChar.traceChar F (Complex.isPrimitiveRoot_exp p hp.ne_zero)
  have hψ : ψ ≠ 1 := AddChar.traceChar_ne_one _
  filter_upwards [estimates ho hψ η hη,eventually_budget F hη] with n hest hb
  intro u v z Y H c E W T h S had hs he hT ht hw hh hc hd g hg
  obtain ⟨B,bud⟩ := hb
  obtain ⟨b,k,M,hb,hex,hje,hL⟩ := choose hs
  have hr := hb.sector he
  have hdeg : z+Y+W.natDegree = v+H := by have := hs.phase;have := hs.right;omega
  rw [← hT] at hr hL
  have ha := amplitude_estimate hr had hex hje hL bud hest.2 hψ ho hw hh hc hd ht g hg
  refine le_trans (le_of_eq (congrArg norm ?_)) ha
  refine sum_congr rfl fun i hi => congrArg (g i * ·) ?_
  exact centered_eq had hψ hr.pos hw hc hdeg i.1 (mem_filter.mp (mem_product.mp hi).1).2 _


end DswBreach.Overlap
end
end
