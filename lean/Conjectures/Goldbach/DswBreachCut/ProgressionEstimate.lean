import Conjectures.Goldbach.DswBreachCut.GramTotal
import Conjectures.Goldbach.DswBreachCut.Cusp.Cusp
import Conjectures.Goldbach.DswBreachCut.AverageEnergy

/- LowPacket -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Low
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.LeftGram
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}

/- The packet estimate follows the divisibility argument in Cusp.HighRows. -/
def packet (D : F[X]) (m : ℕ) (T : Finset (V F H)) : Finset (V F m × V F H) :=
  frequencies F m ×ˢ T.filter fun t => D ∣ t.val

def signal (D : F[X]) (x : V F m × V F H) := x.1.val * (x.2.val / D)

def band (ψ : AddChar F ℂ) (D : F[X]) (m : ℕ) (T : Finset (V F H)) (y : Fin f → F) :=
  ∑ x ∈ packet D m T, ψ (-x.2.val.coeff (H-1)) * evalHead ψ (signal D x) y

lemma signal_mem
    (hf : f+r+1 = H+m) {T : Finset (V F H)} (ht : ∀ t ∈ T, t ≠ 0)
    {x : V F m × V F H} (hx : x ∈ packet D.val m T) :
    signal D.val x ≠ 0 ∧ signal D.val x ∈ V F f := by
  obtain ⟨ha,htx⟩ := mem_product.mp hx
  obtain ⟨hm,hd⟩ := mem_filter.mp htx
  have hd₀ := show x.2.val ≠ 0 from fun h => ht _ hm (Subtype.ext h)
  have hb := (mem_filter.mp ha).2
  have hn := div_ne hd₀ hd D.property.1
  have hn' := mul_ne_zero hb hn
  refine ⟨hn',?_⟩
  have hl := div_lt hd₀ hd D.property.1 ((natDegree_lt_iff_degree_lt hd₀).mpr (mem_degreeLT.mp x.2.property))
  have ha' := mem_degreeLT.mp x.1.property
  rw [← natDegree_lt_iff_degree_lt hb] at ha'
  rw [D.property.2] at hl
  rw [signal,mem_degreeLT,← natDegree_lt_iff_degree_lt hn',natDegree_mul hb hn]
  omega

lemma collisions (budget : lossAt F (n) B)
    (hf : f+r+1 = H+m) (hfn : f ≤ n)
    {T : Finset (V F H)} (ht : ∀ t ∈ T, t ≠ 0)
    {x : V F m × V F H} (hx : x ∈ packet D.val m T) :
    ((packet D.val m T).filter
      (fun y => signal D.val y = signal D.val x)).card ≤
        B * Fintype.card F := by
  let g := signal D.val x
  obtain ⟨hgn,hgm⟩ := signal_mem hf ht hx
  have hdeg : g.natDegree ≤ n :=
    ((natDegree_lt_iff_degree_lt hgn).mpr (mem_degreeLT.mp hgm)).le.trans hfn
  have hdiv := budget g hgn hdeg
  let code := fun y : V F m × V F H => (normalize y.1.val,y.1.val.leadingCoeff)
  calc
    _ ≤ (monicDivisors g ×ˢ (univ : Finset F)).card := by
      refine card_le_card_of_injOn code ?_ ?_
      · intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        have ha := (mem_filter.mp (mem_product.mp hy).1).2
        exact mem_product.mpr ⟨(mem_monicDivisors_iff hgn).mpr
          ⟨monic_normalize ha,(normalize_associated _).dvd.trans ⟨_,he.symm⟩⟩,mem_univ _⟩
      · intro y hy w hw he
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        have ha : y.1.val = w.1.val := by
          calc
            _ = C y.1.val.leadingCoeff * normalize y.1.val := (leadingCoeff_mul_normalize _).symm
            _ = _ := by rw [h₁,h₂,leadingCoeff_mul_normalize]
        obtain ⟨hy,hy'⟩ := mem_filter.mp hy
        obtain ⟨hw,hw'⟩ := mem_filter.mp hw
        have hn := (mem_filter.mp (mem_product.mp hy).1).2
        have hdy := (mem_filter.mp (mem_product.mp hy).2).2
        have hdw := (mem_filter.mp (mem_product.mp hw).2).2
        have hsig := hy'.trans hw'.symm
        unfold signal at hsig
        rw [← ha] at hsig
        have hd := congrArg (D.val * ·) (mul_left_cancel₀ hn hsig)
        rw [EuclideanDomain.mul_div_cancel' D.property.1.ne_zero hdy,
          EuclideanDomain.mul_div_cancel' D.property.1.ne_zero hdw] at hd
        exact Prod.ext (Subtype.ext ha) (Subtype.ext hd)
    _ ≤ _ := by rw [card_product,card_univ]; exact Nat.mul_le_mul_right _ hdiv

lemma packet_mass (budget : lossAt F (n) B)
    (hn : H ≤ n)
    {T : Finset (V F H)} (ht : ∀ t ∈ T, t ≠ 0) (m r : ℕ) :
    (∑ D : M F r, (packet D.val m T).card) ≤
      Fintype.card F ^ m * (T.card * B) := by
  have hf (x : V F H) (hx : x ∈ T) :
      ((univ : Finset (M F r)).filter fun D => D.val ∣ x.val).card ≤ B := by
    have hx₀ := show x.val ≠ 0 from fun h => ht _ hx (Subtype.ext h)
    apply le_trans _ (budget _ hx₀ (((natDegree_lt_iff_degree_lt hx₀).mpr (mem_degreeLT.mp x.property)).le.trans hn))
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro D hD
    exact (mem_monicDivisors_iff hx₀).mpr ⟨D.property.1,(mem_filter.mp hD).2⟩
  simp only [packet,card_product,← mul_sum]
  refine Nat.mul_le_mul ((card_le_univ _).trans_eq (card_V F _)) ?_
  calc
    _ = ∑ x ∈ T, ((univ : Finset (M F r)).filter fun D => D.val ∣ x.val).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ T, B := sum_le_sum hf
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem band_mass (budget : lossAt F (n) B) (hψ : ψ ≠ 1)
    (hn : H ≤ n)
    (hf : f+r+1 = H+m) (hfn : f ≤ n)
    {T : Finset (V F H)} (ht : ∀ t ∈ T, t ≠ 0) :
    (∑ D : M F r, ∑ y : Fin f → F, ‖band ψ D.val m T y‖^2) ≤
      (T.card:ℝ) * (B:ℝ)^2 * (Fintype.card F:ℝ)^(f+m+1) := by
  have hk : (∑ D : M F r, ((packet D.val m T).card:ℝ)) ≤
      (Fintype.card F:ℝ)^m * (T.card * (B:ℝ)) := by
    exact_mod_cast packet_mass budget hn ht m r
  calc
    _ ≤ ∑ D : M F r, ((packet D.val m T).card:ℝ) *
        (((B * Fintype.card F : ℕ):ℝ) * (Fintype.card F:ℝ)^f) := by
      refine sum_le_sum fun D _ => FruitG1.SharpWeight.packet_energy hψ _ (signal D.val)
        (fun x => ψ (-x.2.val.coeff (H-1))) (fun _ hx => (signal_mem hf ht hx).2)
        (fun x _ => by simp) (fun _ hx => collisions budget hf hfn ht hx)
    _ ≤ _ := by
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq
      rw [pow_succ _ (f+m),pow_add _ f,Nat.cast_mul]
      ring



lemma correction_eq (ψ : AddChar F ℂ) (D : M F r) (z H b : ℕ) (y : Fin f → F) :
    correction ψ D.val z H b f y =
    ((Fintype.card F:ℂ)^H / (Fintype.card F:ℂ)^z) *
      (band ψ D.val (b-r) (frequencies F (z+H)) y + ((frequencies F (b-r)).card:ℂ)) := by
  have hf : frequencies F (z+H) = univ.erase 0 := by ext t;simp [frequencies]
  rw [correction,D.property.2,← mul_sum,band,packet,sum_product,hf]
  congr 1
  rw [show ((frequencies F (b-r)).card:ℂ) = ∑ _a ∈ frequencies F (b-r), (1:ℂ) by simp,
    ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_erase_add _ _ (mem_univ (0 : V F (z+H))),sum_filter]
  simp [signal,evalHead,mul_ite]

end DswBreach.Low
end
end

/- LowBound -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Low
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.LeftGram
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}


lemma pow_band {q B : ℝ} (hq : 1 ≤ q) (hz : H ≤ z) (hb : b ≤ 2*z) (hr : r ≤ b) (f : ℕ) :
    (q^H/q^z)^2*(q^(z+H)*B^2*q^(f+(b-r)+1)+q^(r+f+2*(b-r))) ≤
      (B^2+1)*q^(f+2*H+b-r+1) := by
  have hq' := zero_lt_one.trans_le hq
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_add,add_mul,one_mul,add_mul]
  simp only [← pow_mul,← pow_add]
  rw [mul_comm (q^(z+H)),mul_assoc (B^2),mul_left_comm _ (B^2),← pow_add,← pow_add,mul_assoc,
    ← pow_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity))
    (pow_le_pow_right₀ hq (by omega))

theorem correction_mass (hk : lossAt F n B) (hψ : ψ ≠ 1) (hz : H ≤ z) (hb : b ≤ 2*z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hn : z+H ≤ n) (hfn : f ≤ n) :
    (∑ D : M F r, ∑ y : Fin f → F, ‖correction ψ D.val z H b f y‖^2) ≤
      2*((B:ℝ)^2+1)*(Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hq₀ := zero_le_one.trans hq
  let w := fun (D : M F r) (y : Fin f → F) =>
    band ψ D.val (b-r) (frequencies F (z+H)) y
  let c : ℂ := (frequencies F (b-r)).card
  have hpart (D : M F r) (y : Fin f → F) :
      ‖correction ψ D.val z H b f y‖^2 ≤
        2*((q^H/q^z)^2*(‖w D y‖^2 + ‖c‖^2)) := by
    rw [correction_eq,norm_mul,mul_pow,norm_div,norm_pow,norm_pow,Complex.norm_natCast,
      mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le) (sq_nonneg _)
  have hm := band_mass (r := r) (m := b-r) hk hψ hn (by omega : f+r+1 = z+H+(b-r)) hfn
    (T := frequencies F (z+H)) (fun _ hx hh => (mem_filter.mp hx).2 (by rw [hh];rfl))
  have hc : ((frequencies F (z+H)).card:ℝ) ≤ q^(z+H) := by
    unfold q
    exact_mod_cast ((card_le_univ _).trans_eq (card_V F (z+H)))
  apply (sum_le_sum fun D _ => sum_le_sum fun y _ => hpart D y).trans
  simp only [← mul_sum,sum_add_distrib]
  rw [mul_assoc (2:ℝ) ((B:ℝ)^2+1)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (pow_band hq hz hb hr f)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
        (by positivity))) (FruitG1.SharpWeight.zero_pair F r f (b-r))) (sq_nonneg _)

def lowCoeff (B : ℝ) := 2*(B^2+2*(B^2+1))

theorem effective_mass (hk : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hb' : b ≤ 2*z) :
    (∑ D : M F r, ∑ y, ‖effective ψ P.val R.val D.val z H b f y‖^2) ≤
      lowCoeff B*(Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  have hpart (D : M F r) (y : Fin f → F) :
      ‖effective ψ P.val R.val D.val z H b f y‖^2 ≤
        2*(‖weight ψ P.val R.val D.val H b f y‖^2 + ‖correction ψ D.val z H b f y‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
  apply (sum_le_sum fun D _ => sum_le_sum fun y _ => hpart D y).trans
  simp only [← mul_sum,sum_add_distrib]
  rw [lowCoeff,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (FruitG1.SharpWeight.one_weight hk hψ hc hz hn hb hr hf)
    (correction_mass hk hψ hz hb' hr hf (by omega) (by omega))) (by norm_num)


theorem low_pair (hk : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hb' : b ≤ 2*z) (hl : f ≤ 2*z)
    (L : M F r → F[X]) (hL : ∀ D, P.val*R.val ∣ L D) :
    (∑ D : M F r, ‖leftGram (L D) (effective ψ P.val R.val D.val z H b f)‖) ≤
      lowCoeff B*(Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  apply le_trans _ (effective_mass hk hψ hc hz hn hb hr hf hb')
  refine sum_le_sum fun D _ => ?_
  have h := leftGram_le _ _ (mul_ne_zero P.property.1.ne_zero R.property.1.ne_zero)
    (hL D) (effective ψ P.val R.val D.val z H b f)
  rwa [P.property.1.natDegree_mul R.property.1,P.property.2,R.property.2,← two_mul,
    Nat.sub_eq_zero_of_le hl,pow_zero,one_mul] at h

theorem low_all (hk : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hb' : b ≤ 2*z) (hl : f ≤ 2*z)
    (h : F[X]) (L : M F z × M F z → M F r → F[X])
    (hL : ∀ p ∈ modPairs z h, ∀ D, p.1.val*p.2.val ∣ L p D) :
    (∑ p ∈ modPairs z h, ∑ D : M F r,
      ‖leftGram (L p D) (effective ψ p.1.val p.2.val D.val z H b f)‖) ≤
      lowCoeff B*(Fintype.card F:ℝ)^(2*z+f+2*H+b-r+1) := by
  apply le_trans (sum_le_card_nsmul _ _ _ fun p hp =>
    low_pair hk hψ (coprime_modPairs hp) hz hn hb hr hf hb' hl (L p) (hL p hp))
  rw [nsmul_eq_mul,show 2*z+f+2*H+b-r+1 = 2*z+(f+2*H+b-r+1) by omega,pow_add _ (2*z) (f+2*H+b-r+1),mul_left_comm _ (lowCoeff B)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (modPairs_card z h) (by positivity))
    (by unfold lowCoeff; positivity)

end DswBreach.Low
end
end

/- PrimeGram -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Low
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.LeftGram
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}


open DswBreach.Switch DswBreach.Switch.Central DswBreach.Switch.Central.Shell
variable {h W : F[X]} {k δ M₀ x₀ : ℕ}

def forget (p : M F z × M F z) := (p.1.val,p.2.val)
def primeCells (z : ℕ) (h : F[X]) := (modPairs z h).image forget

lemma forget_inj (F : Type) [Field F] (z : ℕ) :
    Function.Injective (forget (F := F) (z := z)) := by
  intro p q he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

lemma primeCells_free (h : F[X]) (hr : r < z) (D : M F r) :
    primeCells z h ⊆ free D.val z ×ˢ free D.val z := by
  intro p hp
  obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
  have hu (P : M F z) (hm : P ∈ primes z h) : P.val ∈ free D.val z := by
    refine mem_filter.mpr ⟨mem_monics.mpr P.property,?_⟩
    apply (mem_filter.mp hm).2.1.coprime_iff_not_dvd.mpr
    intro hv
    have hh := natDegree_le_of_dvd hv D.property.1.ne_zero
    rw [P.property.2,D.property.2] at hh
    omega
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp₁).1
  exact mem_product.mpr ⟨hu _ h1,hu _ h2⟩

lemma primeCells_coprime {p : F[X] × F[X]} (hp : p ∈ primeCells z h) :
    IsCoprime p.1 p.2 := by
  obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
  exact coprime_modPairs hp₁

def primeGram (ψ : AddChar F ℂ) (z H b f r : ℕ) (h : F[X]) (L : M F r → F[X]) :=
  ∑ p ∈ modPairs z h, ∑ D : M F r,
    ‖leftGram (p.1.val*p.2.val*L D) (effective ψ p.1.val p.2.val D.val z H b f)‖

lemma primeGram_eq (ψ : AddChar F ℂ) (H δ x k r : ℕ) (h W : F[X]) :
    primeGram ψ (H+δ) H (δ+x) (2*(H+δ)+k) r h (fun _ => W) =
      leftTotal W ψ H δ x k r (fun _ => primeCells (H+δ) h) := by
  rw [primeGram,sum_comm,leftTotal]
  refine sum_congr rfl fun D _ => ?_
  rw [primeCells,sum_image (forget_inj F _).injOn]
  rfl

lemma primeGram_mono (ψ : AddChar F ℂ) (z H b f r : ℕ) (h : F[X]) (L : M F r → F[X])
    {T : Finset F[X]} (ht : ∀ D, L D ∈ T) :
    primeGram ψ z H b f r h L ≤ ∑ W ∈ T, primeGram ψ z H b f r h (fun _ => W) := by
  unfold primeGram
  rw [sum_comm (s := T)]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm (s := T)]
  exact sum_le_sum fun D _ => single_le_sum (fun _ _ => norm_nonneg _) (ht D)

theorem primeGram_bound (hp : Ledger.Layout H δ (x₀-H) M₀)
    (hH : δ+x₀ ≤ 2*H+M₀) (he : k+2*r+1 = x₀)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hB : 1 ≤ B) (ht : Ledger.Data.bound k (H+δ) x₀ ≤ n) (hk : lossAt F n B)
    (h : F[X]) (L : M F r → F[X]) {T : Finset F[X]} (hT : ∀ D, L D ∈ T) :
    primeGram ψ (H+δ) H (δ+x₀) (2*(H+δ)+k) r h L ≤
      T.card * leftCoeff (Fintype.card F) B n ((δ+x₀-r:ℕ):ℝ) r k *
        (Fintype.card F:ℝ)^(2*(H+δ)+(2*(H+δ)+k)+2*H+(δ+x₀)-r+M₀+6) := by
  have hr : r < H+δ := by have := hp.size; omega
  apply (primeGram_mono _ _ _ _ _ _ _ _ hT).trans
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun W _ => ?_
  rw [primeGram_eq]
  apply le_of_mul_le_mul_left _ (show 0 < ((Fintype.card F:ℝ)^r)^2 by positivity)
  apply (left_estimate hp W hH (by omega) he hψ ho hB ht hk
    _ (primeCells_free h hr) (fun _ _ h => primeCells_coprime h)).trans
  rw [mul_left_comm _ (leftCoeff ..),← pow_mul,← pow_add]
  exact le_of_eq (by congr 2;unfold budget;omega)

end DswBreach.Low
end
end

/- GramCost -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Low
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.LeftGram
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}


open DswBreach.Switch DswBreach.Switch.Central DswBreach.Switch.Central.Shell
variable {h W : F[X]} {k δ M₀ x₀ : ℕ}

open Atlas.Twist Ledger.Data

structure Cap (A x : ℝ) (k : ℕ) : Prop where
  base : 3 ≤ A
  pos : 0 ≤ x
  le : x ≤ A^k

namespace Cap
variable {A x y : ℝ} {i j : ℕ}

lemma prod (h : Cap A x i) (g : Cap A y j) : Cap A (x*y) (i+j) :=
  ⟨h.base,mul_nonneg h.pos g.pos,by
    rw [pow_add]
    exact mul_le_mul h.le g.le g.pos (h.pos.trans h.le)⟩

lemma power (h : Cap A x i) (n : ℕ) : Cap A (x^n) (i*n) :=
  ⟨h.base,pow_nonneg h.pos _,by rw [pow_mul];exact pow_le_pow_left₀ h.pos h.le _⟩

lemma plus (h : Cap A x i) (g : Cap A y j) : Cap A (x+y) (max i j+1) := by
  have hq : 1 ≤ A := by linarith only [h.base]
  refine ⟨h.base,add_nonneg h.pos g.pos,?_⟩
  apply le_trans (add_le_add (h.le.trans (pow_le_pow_right₀ hq (le_max_left i j)))
    (g.le.trans (pow_le_pow_right₀ hq (le_max_right i j))))
  rw [← two_mul,pow_succ,mul_comm _ A]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.base]) (by positivity)

lemma raise (h : Cap A x i) (he : i ≤ j) : x ≤ A^j :=
  h.le.trans (pow_le_pow_right₀ (by linarith only [h.base]) he)

lemma small (ha : 3 ≤ A) (hx : 0 ≤ x) (hu : x ≤ A) : Cap A x 1 :=
  ⟨ha,hx,by rwa [pow_one]⟩

lemma num3 (ha : 3 ≤ A) (hx : 0 ≤ x) (hu : x ≤ 27) : Cap A x 3 :=
  ⟨ha,hx,hu.trans (le_trans (by norm_num : (27:ℝ) ≤ 3^3)
    (pow_le_pow_left₀ (by norm_num) ha _))⟩

lemma all_cost {q K n m r k t : ℝ} (ha : 3 ≤ A)
    (hq : Cap A q 1) (hK : Cap A K 1) (hn : Cap A n 1) (hm : Cap A m 1)
    (hr : Cap A r 1) (hk : Cap A k 1) (ht : Cap A t 1) :
    t*leftCoeff q K (20*n) m r k ≤ A^94 ∧ lowCoeff K ≤ A^94 := by
  have h1 := small ha (show (0:ℝ) ≤ 1 by norm_num) (by linarith)
  have h2 := small ha (show (0:ℝ) ≤ 2 by norm_num) (by linarith)
  have h4 := num3 ha (show (0:ℝ) ≤ 4 by norm_num) (by norm_num)
  have h17 := num3 ha (show (0:ℝ) ≤ 17 by norm_num) (by norm_num)
  have h27 := num3 ha (show (0:ℝ) ≤ 27 by norm_num) le_rfl
  have hN := (num3 ha (show (0:ℝ) ≤ 20 by norm_num) (by norm_num)).prod hn
  have a := hN.plus h1
  have b := hN.plus h2
  have f0 := (hK.prod a).plus h1
  have f1 := ((((b.prod (a.prod f0)).power 2).prod hK).prod hK)
  have f2 := (((b.prod ((hK.power 3).plus (hK.power 3))).prod b).prod f0).prod hK
  have f3 := a.prod (a.prod (((a.prod h4).prod a).prod (hK.power 10)))
  have u := hK.plus (hK.power 3)
  have f4 := (h2.prod (f3.plus (f1.plus f2))).plus (u.power 2)
  have c := (hK.power 4).prod ((h2.prod (u.power 2)).plus (h2.prod (a.prod (hK.power 2))))
  have sq := (hK.power 4).prod
    ((hk.prod ((((hr.plus h1).prod hK).prod f4).prod ((a.power 3).prod hK))).plus c)
  have osc := a.prod ((a.prod (hK.power 5)).prod a)
  have main := b.prod (a.prod f0)
  have co := (osc.plus main).plus u
  have m1 := ((hm.plus h1).prod hK).prod hq
  have k1 := ((hk.plus h1).prod hK).prod hq
  have cr := (((h2.prod (hK.power 4)).prod co).prod hK).prod
    (((hK.prod hq).prod m1).prod ((h2.prod k1).prod m1))
  have ex := (h27.plus (h17.prod hm)).prod (hK.power 7)
  have high := ht.prod (((h2.prod sq).plus cr).plus ex)
  have lo := h2.prod ((hK.power 2).plus (h2.prod ((hK.power 2).plus h1)))
  exact ⟨high.raise (by decide),lo.raise (by decide)⟩

end Cap


variable {e : ℝ}

lemma budget_cost (bud : Budget F n e B)
    (hm : m ≤ n) (hr : r ≤ n) (hk : k ≤ n) (ht : f ≤ B) :
    f*leftCoeff (Fintype.card F) B (↑(20*n:ℕ)) m r k ≤
      ((Fintype.card F:ℝ)^e)^94 ∧ lowCoeff B ≤ ((Fintype.card F:ℝ)^e)^94 := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hn := bud.count
  have hA := bud.constant
  let A := (Fintype.card F:ℝ)^e
  have hq' : (Fintype.card F:ℝ) ≤ A := Real.self_le_rpow_of_one_le hq bud.unit
  have hc := Cap.all_cost hA
    (Cap.small hA (by positivity) (hq'))
    (Cap.small hA (by positivity) (bud.bound))
    (Cap.small hA (by positivity) (hn))
    (Cap.small hA (by positivity) ((Nat.cast_le.mpr hm).trans (hn)))
    (Cap.small hA (by positivity) ((Nat.cast_le.mpr hr).trans (hn)))
    (Cap.small hA (by positivity) ((Nat.cast_le.mpr hk).trans hn))
    (Cap.small hA (by positivity) ((Nat.cast_le.mpr ht).trans (bud.bound)))
  push_cast
  exact hc


lemma budget_one (bud : Budget F n e B) : 1 ≤ B := by
  have h := bud.loss 1 one_ne_zero (by simp)
  have hm : (1 : F[X]) ∈ monicDivisors (1:F[X]) :=
    (mem_monicDivisors_iff one_ne_zero).mpr ⟨monic_one,dvd_rfl⟩
  exact (card_pos.mpr ⟨_,hm⟩).trans_le h

lemma absorb (bud : Budget F n e B) {A c : ℝ} {j j' : ℕ}
    (ha : A ≤ c*(Fintype.card F:ℝ)^j)
    (hc : c ≤ ((Fintype.card F:ℝ)^e)^94) (hj : j ≤ j'+6) :
    A ≤ (Fintype.card F:ℝ)^((j':ℝ)+100*e) := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hq₀ := zero_lt_one.trans_le hq
  apply ha.trans
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [← Real.rpow_mul_natCast hq₀.le,← Real.rpow_natCast _ j,← Real.rpow_add hq₀]
  apply Real.rpow_le_rpow_of_exponent_le hq
  have hj' : (j:ℝ) ≤ j'+(6:ℝ) := by exact_mod_cast hj
  norm_num
  linarith only [bud.unit,hj']

end DswBreach.Low
end
end

/- JointGram -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Low
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.LeftGram
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}


open DswBreach.Switch DswBreach.Switch.Central DswBreach.Switch.Central.Shell
variable {h W : F[X]} {k δ M₀ x₀ : ℕ}

variable {e : ℝ}

structure Fit (z H b M : ℕ) : Prop where
  short : H ≤ z
  width : b ≤ 2*z
  size : b ≤ 2*H+M
  lay : Ledger.Layout H (z-H) (b-z) M

lemma Fit.lower (s : Fit z H b M₀) {c : ℕ} (h : c ≤ b) : Fit z H c M₀ := by
  obtain ⟨h₁,h₂,h₃,a₁,a₂,a₃,a₄,a₅⟩ := s
  exact ⟨h₁,h.trans h₂,h.trans h₃,by constructor <;> omega⟩

theorem fixed_bound (bud : Budget F n e B) (hp : Fit (H+δ) H (δ+x₀) M₀)
    (hz : H+δ ≤ n) (hb : δ+x₀ ≤ n) (he : k+2*r+1 = x₀)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (h : F[X]) (L : M F r → F[X]) {T : Finset F[X]} (hT : ∀ D, L D ∈ T)
    (ht : T.card ≤ B) :
    primeGram ψ (H+δ) H (δ+x₀) (2*(H+δ)+k) r h L ≤
      (Fintype.card F:ℝ)^(((2*(H+δ)+(2*(H+δ)+k)+2*H+(δ+x₀)-r+M₀:ℕ):ℝ)+100*e) := by
  have ha := hp.lay
  rw [show H+δ-H = δ by omega,show δ+x₀-(H+δ) = x₀-H by omega] at ha
  apply absorb bud (primeGram_bound ha hp.size he hψ ho (budget_one bud)
    (by unfold Ledger.Data.bound;omega) bud.loss h L hT)
  · exact (budget_cost bud (by omega) (by omega) (by omega) ht).1
  omega

theorem corrected_gram (bud : Budget F n e B) (hp : Fit z H b M₀)
    (hz : z ≤ n) (hb : b ≤ n) (hr : r < b) (hf : f+2*r+1 = z+H+b)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (h : F[X]) (L : M F r → F[X]) {T : Finset F[X]} (hT : ∀ D, L D ∈ T)
    (ht : T.card ≤ B) :
    (∑ p ∈ modPairs z h, ∑ D : M F r,
      ‖leftGram (p.1.val*p.2.val*L D)
        (effective ψ p.1.val p.2.val D.val z H b f)‖) ≤
      (Fintype.card F:ℝ)^(((2*z+f+2*H+b-r+M₀:ℕ):ℝ)+100*e) := by
  rcases le_total f (2*z) with hl|hl
  · have hh := low_all bud.loss hψ hp.short hz hb hr.le hf hp.width hl h
      (fun p D => p.1.val*p.2.val*L D) (fun _ _ _ => dvd_mul_right ..)
    apply absorb bud hh (budget_cost bud (le_refl n) (le_refl n) (le_refl n) ht).2
    omega
  obtain ⟨δ,rfl⟩ := Nat.exists_eq_add_of_le hp.short
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨x₀,rfl⟩ := Nat.exists_eq_add_of_le (by omega : δ ≤ b)
  exact fixed_bound bud hp hz hb (by omega : k+2*r+1 = x₀) hψ ho h L hT ht

end DswBreach.Low
end
end

/- Route -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Transfer
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}


def anchor (p : M F z × M F z) (D : M F r) :=
  if p.1.val ∣ D.val then p.2.val
  else if p.2.val ∣ D.val then p.1.val else p.1.val*p.2.val

def spare (p : M F z × M F z) (D : M F r) (W : F[X]) :=
  if p.1.val ∣ D.val then p.1.val*W
  else if p.2.val ∣ D.val then p.2.val*W else W

def drop (p : M F z × M F z) (D : M F r) :=
  if p.1.val ∣ D.val ∨ p.2.val ∣ D.val then z else 0

def level (p : M F z × M F z) (W : F[X]) (D : M F r) (J : M F s) :=
  levelMod (anchor p D) (spare p D W) (D.val*J.val)

omit [Fintype F] in
lemma anchor_spec (p : M F z × M F z) (D : M F r) (hw : W.Monic) :
    (anchor p D).Monic ∧ (spare p D W).Monic ∧
      anchor p D * spare p D W = p.1.val*p.2.val*W ∧
      (anchor p D).natDegree+drop p D = 2*z ∧ drop p D ≤ z := by
  have h₁ := p.1.property.1
  have h₂ := p.2.property.1
  by_cases ha : p.1.val ∣ D.val
  · simp only [anchor,spare,drop,ha,ite_true,true_or,p.2.property.2]
    exact ⟨h₂,h₁.mul hw,by ring,by omega,le_rfl⟩
  by_cases hb : p.2.val ∣ D.val
  · simp only [anchor,spare,drop,ha,hb,ite_false,ite_true,or_true,p.1.property.2]
    exact ⟨h₁,h₂.mul hw,by ring,by omega,le_rfl⟩
  simp only [anchor,spare,drop,ha,hb,ite_false,or_self,h₁.natDegree_mul h₂,
    p.1.property.2,p.2.property.2]
  exact ⟨h₁.mul h₂,hw,trivial,by omega,by omega⟩

lemma anchor_coprime (hp : p ∈ modPairs z h) (hr : r < 2*z) (hs : s < z)
    (D : M F r) (J : M F s) : IsCoprime (D.val*J.val) (anchor p D) := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  have h₁ := (mem_filter.mp ha).2.1
  have h₂ := (mem_filter.mp hb).2.1
  have hj := small_unit hp J.2.1 (by rw [J.2.2]; omega)
  by_cases hx : p.1.val ∣ D.val
  · have hy : ¬ p.2.val ∣ D.val := by
      intro hh
      have hd := natDegree_le_of_dvd ((coprime_modPairs hp).mul_dvd hx hh) D.property.1.ne_zero
      rw [p.1.property.1.natDegree_mul p.2.property.1,p.1.property.2,p.2.property.2,
        D.property.2] at hd
      omega
    rw [anchor,ite_eq_left hx]
    exact (h₂.coprime_iff_not_dvd.mpr hy).symm.mul_left
      (hj.of_isCoprime_of_dvd_right (dvd_mul_left ..))
  have h₃ := (h₁.coprime_iff_not_dvd.mpr hx).symm
  rw [anchor,ite_eq_right hx]
  split
  · exact h₃.mul_left (hj.of_isCoprime_of_dvd_right (dvd_mul_right ..))
  next hy => exact (h₃.mul_right (h₂.coprime_iff_not_dvd.mpr hy).symm).mul_left hj

lemma level_info (hp : p ∈ modPairs z h) (hw : W.Monic) (hhw : IsCoprime h W)
    (D : M F r) (J : M F s) :
    (level p W D J).Monic ∧ IsCoprime (level p W D J) h ∧
      2*z ≤ (level p W D J).natDegree+drop p D ∧ z ≤ (level p W D J).natDegree := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  have hc := ((mem_filter.mp ha).2.2.mul_left (mem_filter.mp hb).2.2).mul_left hhw.symm
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := anchor_spec p D hw
  obtain ⟨hm,hd,hle⟩ := level_spec h₁ h₂ (D.2.1.mul J.2.1)
  rw [h₃] at hle
  have hl := natDegree_le_of_dvd hd hm.ne_zero
  unfold level
  exact ⟨hm,hc.of_isCoprime_of_dvd_left hle,by omega,by omega⟩


omit [Fintype F] in
lemma short_avoids (P : M F z) (D : M F r) (hr : r < z) : ¬ P.val ∣ D.val := by
  intro hv
  have hl := natDegree_le_of_dvd hv D.property.1.ne_zero
  rw [P.2.2,D.2.2] at hl
  omega

omit [Fintype F] in
lemma full_level (W : F[X]) (p : M F z × M F z) (D : M F r) (J : M F s) (hr : r < z) :
    level p W D J = p.1.val*p.2.val*(W / content W (D.val*J.val)) := by
  simp only [level,levelMod,anchor,spare,short_avoids p.1 D hr,short_avoids p.2 D hr,ite_false]

lemma drop_single (P : M F z) (r : ℕ) :
    (∑ D : M F r, if P.val ∣ D.val then (Fintype.card F:ℝ)^z else 0) ≤
      (Fintype.card F:ℝ)^r := by
  by_cases hr : r < z
  · simp only [fun D => short_avoids P D hr,ite_false,sum_const_zero]
    positivity
  rw [← sum_filter,sum_const,
    Conjectures.Goldbach.DswProp26Analytic.card_M_dvd_eq P.2.1 (by rw [P.2.2];omega),
    P.2.2,nsmul_eq_mul,Nat.cast_pow,← pow_add,Nat.sub_add_cancel (by omega : z ≤ r)]

lemma drop_mass (p : M F z × M F z) (r : ℕ) :
    (∑ D : M F r, (Fintype.card F:ℝ)^(drop p D)) ≤ 3*(Fintype.card F:ℝ)^r := by
  let q := (Fintype.card F:ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hu (D : M F r) :
      q^(drop p D) ≤ 1 + (if p.1.val ∣ D.val then q^z else 0) +
        (if p.2.val ∣ D.val then q^z else 0) := by
    unfold drop
    by_cases h₁ : p.1.val ∣ D.val <;> by_cases h₂ : p.2.val ∣ D.val <;>
      simp only [h₁,h₂,or_true,or_false,ite_false,ite_true,pow_zero] <;>
      linarith [pow_nonneg hq z]
  apply (sum_le_sum (fun D _ => hu D)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,mul_one]
  unfold q
  linarith only [drop_single p.1 r,drop_single p.2 r]

theorem expanded (ψ : AddChar F ℂ) (hp : p ∈ modPairs z h) (hw : W.Monic)
    (D : M F r) (J : M F s) (hy : b ≤ Y) (hk : k < z) (hr : r+s < b) (hs : s ≤ k)
    (ht : b ≤ 2*z) (hd : d+(r+s) = 2*z+W.natDegree+Y) (a : F[X]) :
    (∑ C : M F k, ∑ ξ ∈ frequencies F b, ∑ U : M F Y,
      layerTerm ψ (p.1.val*p.2.val*W*U.val) h a ξ.val C.val J D) =
      (moebius F J.val:ℂ) * (Fintype.card F:ℂ)^(r+s) *
        (if D.val ∣ a then ∑ x ∈ frequencies F (b-s-r),
          FruitG1.Cusp.completeSum ψ (level p W D J) h d (k-s) (x.val*(a/D.val)) else 0) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := anchor_spec p D hw
  have he := congrArg natDegree h₃
  rw [h₁.natDegree_mul h₂,(p.1.2.1.mul p.2.2.1).natDegree_mul hw,
    p.1.2.1.natDegree_mul p.2.2.1,p.1.2.2,p.2.2.2] at he
  rw [← h₃]
  exact layer_sum ψ h a h₁ h₂ D J (fun _ => anchor_coprime hp (by omega) (by omega) D J)
    (by omega) (by omega) (by omega) (by omega)

end DswBreach.Transfer
end
end

/- CorrectionWave -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Transfer
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}


omit [Fintype F] in
lemma product_length {a : V F (b-r)} (ha : a.val ≠ 0) (t : V F (z+H))
    (hd : D.val ∣ t.val) (hf : f+2*r+1 = z+H+b) :
    a.val*(t.val/D.val) ∈ V F f := by
  by_cases ht : t.val = 0
  · rw [ht,EuclideanDomain.zero_div,mul_zero]
    exact (V F f).zero_mem
  have hs := div_lt ht hd D.2.1 ((natDegree_lt_iff_degree_lt ht).mpr (mem_degreeLT.mp t.2))
  have hq := div_ne ht hd D.2.1
  have hl := (natDegree_lt_iff_degree_lt ha).mpr (mem_degreeLT.mp a.2)
  rw [D.2.2] at hs
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt (mul_ne_zero ha hq),natDegree_mul ha hq]
  omega

def factor (ψ : AddChar F ℂ) (t : V F (z+H)) :=
  (Fintype.card F:ℂ)^H / (Fintype.card F:ℂ)^z * ψ (-t.val.coeff (z+H-1))

def artificial (ψ : AddChar F ℂ) (L h : F[X]) (d g z H b : ℕ) (D : M F r) :=
  ∑ t : V F (z+H), factor (z := z) (H := H) ψ t *
    (if D.val ∣ t.val then ∑ a ∈ frequencies F (b-r),
      FruitG1.Cusp.completeSum ψ L h d g (a.val*(t.val/D.val)) else 0)

lemma artificial_eq (hψ : ψ ≠ 1) (L h : F[X]) (d g : ℕ) (D : M F r)
    (hf : f+2*r+1 = z+H+b) :
    artificial ψ L h d g z H b D =
      (Fintype.card F:ℂ)^g * pairing ψ L h d g (correction ψ D.val z H b f) := by
  rw [pairing,← entry_eq hψ]
  have hw : correction ψ D.val z H b f = fun y : Fin f → F =>
      ∑ t : V F (z+H), ∑ a ∈ frequencies F (b-r),
        if D.val ∣ t.val then factor (z := z) (H := H) ψ t *
          evalHead ψ (a.val*(t.val/D.val)) y else 0 := by
    funext y
    rw [correction,D.2.2,sum_comm (s := (univ : Finset (V F (z+H))))]
    simp only [mul_sum,mul_ite,mul_zero,factor,mul_assoc]
  rw [hw]
  simp_rw [entry_sum]
  unfold artificial
  refine sum_congr rfl fun t _ => ?_
  by_cases hd : D.val ∣ t.val
  · simp only [hd,ite_true,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    exact (entry_wave ψ L h d g _ (product_length (mem_filter.mp ha).2 t hd hf)).symm
  simp [hd,entry]

def patch (ψ : AddChar F ℂ) (Y H b k : ℕ) (W h : F[X]) (p : M F z × M F z)
    (J : M F s) (D : M F r) :=
  ∑ C : M F k, ∑ t : V F (z+H), factor (z := z) (H := H) ψ t *
    ∑ ξ ∈ frequencies F b, ∑ U : M F Y,
      layerTerm ψ (p.1.val*p.2.val*W*U.val) h t.val ξ.val C.val J D

lemma patch_eq (hψ : ψ ≠ 1) (hw : W.Monic) (hp : p ∈ modPairs z h) (D : M F r) (J : M F s)
    (hy : b ≤ Y) (hk : k < z) (hr : r+s < b) (hs : s ≤ k) (ht : b ≤ 2*z)
    (hd : d+(r+s) = 2*z+W.natDegree+Y) (hf : f+2*r+1 = z+H+(b-s)) :
    patch ψ Y H b k W h p J D =
      (moebius F J.val:ℂ)*(Fintype.card F:ℂ)^(r+k)*
        pairing ψ (level p W D J) h d (k-s) (correction ψ D.val z H (b-s) f) := by
  calc
    _ = (moebius F J.val:ℂ)*(Fintype.card F:ℂ)^(r+s)*
        artificial ψ (level p W D J) h d (k-s) z H (b-s) D := by
      rw [patch,artificial,sum_comm,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_sum,expanded ψ hp hw D J hy hk hr hs ht hd,mul_left_comm]
    _ = _ := by
      rw [artificial_eq hψ _ _ _ _ _ hf,← mul_assoc,mul_assoc (moebius F J.val:ℂ),
        ← pow_add,show r+s+(k-s) = r+k by omega]


def adjusted (ψ : AddChar F ℂ) (Y H b k : ℕ) (W h : F[X]) (p : M F z × M F z)
    (J : M F s) (D : M F r) :=
  component ψ Y H b k W h p J D - patch ψ Y H b k W h p J D

theorem adjusted_eq (hψ : ψ ≠ 1) (hw : W.Monic) (hp : p ∈ modPairs z h) (D : M F r) (J : M F s)
    (hy : b ≤ Y) (hk : k < z) (hr : r+s < b) (hs : s ≤ k) (ht : b ≤ 2*z)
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
  rw [adjusted,patch_eq hψ hw hp D J hy hk hr hs ht hd hf,hv,mul_sub]
  congr 1
  calc
    _ = (moebius F J.val:ℂ)*(Fintype.card F:ℂ)^(r+s)*
        weightedSum ψ (level p W D J) h d (k-s) H (b-s) p.1 p.2 D := by
      rw [FruitG1.Cusp.component,weightedSum,sum_comm,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun t' _ => ?_
      rw [← mul_sum,expanded ψ hp hw D J hy hk hr hs ht hd,mul_left_comm]
    _ = _ := by
      rw [weighted_eq hψ _ _ _ _ _ _ _ hf,← mul_assoc,mul_assoc (moebius F J.val:ℂ),
        ← pow_add,show r+s+(k-s) = r+k by omega]

end DswBreach.Transfer
end
end

/- PatchSum -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Transfer
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}


open DswBreach.Duplicates

lemma decoded (ψ : AddChar F ℂ) (Q h : F[X]) (C : M F k) (z H b Y : ℕ) :
    (∑ U : M F Y, detected ψ z H b (Q*U.val) C.val h) =
      ∑ t : V F (z+H), factor (z := z) (H := H) ψ t *
        ∑ ξ : V F b, ∑ U : M F Y, determinant ψ (Q*U.val) h t.val (C.val*ξ.val) := by
  simp only [detected,factor,mul_assoc,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_comm

lemma decoded_zero (ψ : AddChar F ℂ) (Q h : F[X]) (C : M F k) (z H Y : ℕ) :
    (∑ U : M F Y, detected ψ z H 0 (Q*U.val) C.val h) =
      ∑ t : V F (z+H), factor (z := z) (H := H) ψ t *
        ∑ U : M F Y, determinant ψ (Q*U.val) h t.val 0 := by
  rw [decoded]
  have hf : frequencies F 0 = ∅ := eq_empty_iff_forall_notMem.mpr
    fun ξ hξ => (mem_filter.mp hξ).2 ((mem_V_zero_iff F).mp ξ.property)
  refine sum_congr rfl fun t _ => ?_
  rw [with_zero,hf,sum_empty,add_zero,Submodule.coe_zero,mul_zero]

lemma column_gap (hψ : ψ ≠ 1) {Q : F[X]} (hq : Q.Monic) (h : F[X])
    (C : M F k) (z H b Y : ℕ) :
    (∑ U : M F Y, detected ψ z H b (Q*U.val) C.val h) -
      (∑ U : M F Y, detected ψ z H 0 (Q*U.val) C.val h) =
      strata F b k fun _ _ J D =>
        ∑ t : V F (z+H), factor (z := z) (H := H) ψ t *
          ∑ ξ ∈ frequencies F b, ∑ U : M F Y,
            layerTerm ψ (Q*U.val) h t.val ξ.val C.val J D := by
  rw [decoded,decoded_zero,← sum_sub_distrib]
  simp_rw [split_column hψ hq,mul_add,add_sub_cancel_left,mul_strata,strata_sum]

def patchSum (ψ : AddChar F ℂ) (z Y H b k : ℕ) (W h : F[X]) :=
  ∑ r ∈ range b, ∑ s ∈ range (min (k+1) (b-r)), ∑ J : M F s,
    ∑ p ∈ modPairs z h, ∑ D : M F r, patch ψ Y H b k W h p J D

theorem patch_total (hψ : ψ ≠ 1) (hw : W.Monic) (z Y H b k : ℕ) (h : F[X]) :
    patchSum ψ z Y H b k W h =
      total ψ z Y H b k W h (modPairs z h) - total ψ z Y H 0 k W h (modPairs z h) := by
  unfold Duplicates.total
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib (s := modPairs z h)]
  have hc (C : M F k) (p : M F z × M F z) :=
    column_gap hψ ((p.1.property.1.mul p.2.property.1).mul hw) h C z H b Y
  simp_rw [hc,strata_sum]
  unfold patchSum strata patch
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun J _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun D _ => sum_comm

def adjustedSum (ψ : AddChar F ℂ) (z Y H b k : ℕ) (W h : F[X]) :=
  ∑ r ∈ range b, ∑ s ∈ range (min (k+1) (b-r)), ∑ J : M F s,
    ∑ p ∈ modPairs z h, ∑ D : M F r, adjusted ψ Y H b k W h p J D

theorem split_main (ψ : AddChar F ℂ) (z Y H b k : ℕ) (W h : F[X]) :
    mainTerm ψ z Y H b k W h =
      adjustedSum ψ z Y H b k W h + patchSum ψ z Y H b k W h := by
  simp only [adjustedSum,adjusted,sum_sub_distrib,mainTerm,patchSum,sub_add_cancel]

end DswBreach.Transfer
end
end

/- RouteGram -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Transfer
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}


lemma full_left (bud : Budget F n e B) (hp : Low.Fit z H b M₀)
    (hz : z ≤ n) (hb : b ≤ n) (hr : r < b) (hf : f+2*r+1 = z+H+b)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hw' : W.natDegree ≤ n) (h : F[X]) (J : M F s)
    (hr' : r < z) :
    (∑ p ∈ modPairs z h, ∑ D : M F r,
      ‖leftGram (level p W D J) (effective ψ p.1.val p.2.val D.val z H b f)‖) ≤
      (Fintype.card F:ℝ)^(((2*z+f+2*H+b-r+M₀:ℕ):ℝ)+100*e) := by
  have ht (D : M F r) : W / content W (D.val*J.val) ∈ monicDivisors W := by
    obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hw
      (content_spec hw (D.val*J.val)).1
    exact (mem_monicDivisors_iff hw.ne_zero).mpr ⟨hm,⟨_,he.symm.trans (mul_comm ..)⟩⟩
  simp_rw [fun p D => full_level W p D J hr']
  exact Low.corrected_gram bud hp hz hb hr hf hψ ho h (fun D => W / content W (D.val*J.val))
    ht (bud.loss W hw.ne_zero (by omega))

lemma thin_pair (bud : Budget F n e B) (hp : p ∈ modPairs z h)
    (hz : z ≤ n) (hb : b ≤ n) (hh : H ≤ z) (hr : r < b)
    (hf : f+2*r+1 = z+H+b) (hψ : ψ ≠ 1) (ht : H+b ≤ 2*z) (hr' : z ≤ r)
    (hw : W.Monic) (hhw : IsCoprime h W) (J : M F s) :
    (∑ D : M F r,
      ‖leftGram (level p W D J) (effective ψ p.1.val p.2.val D.val z H b f)‖) ≤
      Low.lowCoeff B*(Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  apply le_trans _ (Low.effective_mass bud.loss hψ (coprime_modPairs hp) hh hz hb
    hr.le hf (by omega))
  refine sum_le_sum fun D _ => ?_
  have hv := level_info hp hw hhw D J
  have hy := FruitG1.LeftGram.leftGram_le _ _ hv.1.ne_zero (dvd_refl _)
    (effective ψ p.1.val p.2.val D.val z H b f)
  have h₁ := hv.2.2.2
  rwa [Nat.sub_eq_zero_of_le (by omega : f ≤ (level p W D J).natDegree),
    pow_zero,one_mul] at hy

theorem left_bound (bud : Budget F n e B) (hp : Low.Fit z H b M₀)
    (hz : z ≤ n) (hb : b ≤ n) (hr : r < b) (hf : f+2*r+1 = z+H+b)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F)) (ht : H+b ≤ 2*z)
    (hw : W.Monic) (hw' : W.natDegree ≤ n) (hhw : IsCoprime h W) (J : M F s) :
    (∑ p ∈ modPairs z h, ∑ D : M F r,
      ‖leftGram (level p W D J) (effective ψ p.1.val p.2.val D.val z H b f)‖) ≤
      (Fintype.card F:ℝ)^(((2*z+f+2*H+b-r+M₀:ℕ):ℝ)+100*e) := by
  rcases lt_or_ge r z with hr'|hr'
  · exact full_left bud hp hz hb hr hf hψ ho hw hw' h J hr'
  apply le_trans (sum_le_card_nsmul _ _ _ (fun _ hu =>
    thin_pair bud hu hz hb hp.short hr hf hψ ht hr' hw hhw J))
  rw [nsmul_eq_mul,mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (modPairs_card z h) (by positivity)) (by unfold Low.lowCoeff;positivity))
  rw [← pow_add]
  exact Low.absorb bud le_rfl (Low.budget_cost bud (le_refl n) (le_refl n) (le_refl n)
    (le_refl B)).2 (by omega)

end DswBreach.Transfer
end
end

/- RouteRight -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Transfer
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}


lemma gram_cauchy {α β : Type} (S : Finset α) (T : Finset β)
    (a l u : α → β → ℂ)
    (ha : ∀ p ∈ S, ∀ D ∈ T, ‖a p D‖^2 ≤ ‖u p D‖*‖l p D‖) :
    ‖∑ p ∈ S, ∑ D ∈ T, a p D‖^2 ≤
      (∑ p ∈ S, ∑ D ∈ T, ‖u p D‖)*(∑ p ∈ S, ∑ D ∈ T, ‖l p D‖) := by
  have hs := sum_mul_sq_le_sq_mul_sq (S ×ˢ T)
    (fun p => Real.sqrt ‖u p.1 p.2‖) (fun p => Real.sqrt ‖l p.1 p.2‖)
  simp only [sum_product,Real.sq_sqrt (norm_nonneg _)] at hs
  apply le_trans _ hs
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun p hp => (norm_sum_le ..).trans (sum_le_sum fun D hd => ?_)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (norm_nonneg _),Real.sq_sqrt (norm_nonneg _)]
  exact ha p hp D hd

def rightRate (n z k : ℝ) := n+1+max 0 ((n+1+3*k)/2-2*z)

lemma right_drop (hr : RightBound ψ n e) (hp : p ∈ modPairs z h)
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hz : z ≤ n) (hsk : s ≤ k) (hk : 2*k+1 ≤ z) (hd : h.natDegree+K = n+1)
    (D : M F r) (J : M F s) :
    ‖rightGram ψ (level p W D J) h (k-s) K‖ ≤
      (Fintype.card F:ℝ)^(drop p D)*(Fintype.card F:ℝ)^(rightRate n z k+2*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  obtain ⟨hm,hc,hl,hz'⟩ := level_info hp hw hhw D J
  apply (hr _ _ _ _ hm hh hc hd (by omega) (by omega)).trans
  rw [← Real.rpow_natCast,← Real.rpow_add (zero_lt_one.trans hq)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  rw [Nat.cast_sub hsk]
  have h₁ : 2*(z:ℝ) ≤ (level p W D J).natDegree+(drop p D:ℝ) := by exact_mod_cast hl
  unfold rightRate
  have hu := le_max_right (0:ℝ) (((n:ℝ)+1+3*k)/2-2*z)
  have hu₀ := le_max_left (0:ℝ) (((n:ℝ)+1+3*k)/2-2*z)
  rcases le_total (0:ℝ) (((n:ℝ)+1+3*((k:ℝ)-s))/2-(level p W D J).natDegree) with h1|h1
  · rw [max_eq_right h1]
    linarith only [hu,h₁,Nat.cast_nonneg s (α := ℝ)]
  rw [max_eq_left h1]
  linarith only [hu₀,Nat.cast_nonneg (drop p D) (α := ℝ)]

lemma right_total (bud : Budget F n e B) (hr : RightBound ψ n e) (hw : W.Monic)
    (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hz : z ≤ n) (hsk : s ≤ k) (hk : 2*k+1 ≤ z) (hd : h.natDegree+K = n+1)
    (r : ℕ) (J : M F s) :
    (∑ p ∈ modPairs z h, ∑ D : M F r, ‖rightGram ψ (level p W D J) h (k-s) K‖) ≤
      (Fintype.card F:ℝ)^(2*z+r)*(Fintype.card F:ℝ)^(rightRate n z k+3*e) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by unfold q;positivity
  apply (sum_le_sum (fun p hp => sum_le_sum fun D _ =>
    right_drop hr hp hw hh hhw hz hsk hk hd D J)).trans
  simp_rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (sum_le_card_nsmul _ _ _ fun p _ => drop_mass p r)
    (by positivity)).trans
  rw [nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (modPairs_card z h) (by positivity)) (by positivity))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right bud.constant (by positivity)) (by positivity)) (by positivity)).trans
  change q^(2*z)*(q^e*q^r)*q^(rightRate n z k+2*e) ≤ q^(2*z+r)*q^(rightRate n z k+3*e)
  rw [pow_add,show rightRate n z k+3*e = e+(rightRate n z k+2*e) by ring,Real.rpow_add hq e (rightRate n z k+2*e)]
  exact le_of_eq (by ring)


theorem paired (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hp : Low.Fit z H b M₀) (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hw' : W.natDegree ≤ n)
    (hz : z ≤ n) (hb : b ≤ n) (ht : H+b ≤ 2*z) (hrs : r+s < b) (hsk : s ≤ k)
    (hk : 2*k+1 ≤ z) (hf : f+2*r+1 = z+H+(b-s)) (hd : h.natDegree+K = n+1)
    (heq : k-s+1+K+f+h.natDegree = 2*d) (J : M F s) :
    ‖∑ p ∈ modPairs z h, ∑ D : M F r, pairing ψ (level p W D J) h d (k-s)
      (effective ψ p.1.val p.2.val D.val z H (b-s) f)‖^2 ≤
      (Fintype.card F:ℝ)^(2*z+r) * (Fintype.card F:ℝ)^(rightRate n z k+3*e) *
        (Fintype.card F:ℝ)^(((2*z+f+2*H+(b-s)-r+M₀:ℕ):ℝ)+100*e) := by
  apply (gram_cauchy _ _ _
    (fun p D => leftGram (level p W D J)
      (effective ψ p.1.val p.2.val D.val z H (b-s) f))
    (fun p D => rightGram ψ (level p W D J) h (k-s) K)
    (fun p hu D _ => paired_bound ψ (level_info hu hw hhw D J).1 hh
      (level_info hu hw hhw D J).2.1 heq _)).trans
  exact mul_le_mul (right_total bud hr hw hh hhw hz hsk hk hd r J)
    (left_bound bud (hp.lower (Nat.sub_le b s)) hz (by omega) (by omega) hf hψ ho (by omega)
      hw hw' hhw J) (by positivity) (by positivity)

end DswBreach.Transfer
end
end

/- Sector -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Transfer
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}


structure Sector (n z Y H c v w b k M : ℕ) (e : ℝ) : Prop where
  short : H < z
  pos : 0 < H
  dual : b+k+1+v = 2*z+Y+w
  relation : z+Y+w+v = n+H
  freq : b ≤ Y
  cap : H+b ≤ 2*z
  fit : Low.Fit z H b M
  small : 2*k+1 ≤ z
  low : b ≤ H+z
  order : c ≤ v
  wide : H ≤ v+(k+1)
  diagonal : (z:ℝ)+Y+(v+((k:ℝ)+1))+H+1000*e ≤ 2*z+Y+c
  zero : 2*(z:ℝ)+2*H+Y+w+1000*e ≤ (b:ℝ)+2*z+Y+c
  margin : (M:ℝ)+max 0 (((n:ℝ)+1+3*k)/2-2*z)+1000*e ≤ 2*(Y:ℝ)+2*c-z-3*H-n
  extra : 2*(H:ℝ)+k+1000*e ≤ c
  shift : (v:ℝ)+w+H+2*k+1+1000*e ≤ z+c

namespace Sector
variable {w : ℕ}

lemma sizes (a : Sector n z Y H c V₀ w b k M₀ e) :
    z ≤ n ∧ Y ≤ n ∧ H ≤ n ∧ b ≤ n ∧ V₀ ≤ n ∧ w ≤ n ∧ k ≤ n := by
  have := a.relation
  have := a.dual
  have := a.short
  have := a.freq
  have := a.small
  have := a.wide
  omega

omit [Fintype F] in
lemma lengths (a : Sector n z Y H c V₀ w b k M₀ e)
    (hrs : r+s < b) (hsk : s ≤ k) (hd : h.natDegree ≤ n) :
    ∃ d f K : ℕ, d+(r+s) = 2*z+w+Y ∧ f+2*r+1 = z+H+(b-s) ∧
      h.natDegree+K = n+1 ∧ k-s+1+K+f+h.natDegree = 2*d := by
  have := a.relation
  have := a.dual
  have := a.low
  have := a.freq
  refine ⟨2*z+w+Y-(r+s),z+H+(b-s)-(2*r+1),n+1-h.natDegree,?_⟩
  omega

lemma power (a : Sector n z Y H c V₀ w b k M₀ e)
    {q : ℝ} (hq : 1 < q) (he : 1 ≤ e) (hrs : r+s < b) (hf : f+2*r+1 = z+H+(b-s)) :
    (q^(r+k))^2*(q^(2*z+r)*q^(rightRate n z k+3*e)*
        q^(((2*z+f+2*H+(b-s)-r+M₀:ℕ):ℝ)+100*e)) ≤
      (q^((b:ℝ)+k+2*z+Y+c-202*e-s))^2 := by
  have hq₀ := zero_lt_one.trans hq
  have hf' : (f:ℝ)+2*r+1 = z+H+((b-s:ℕ):ℝ) := by exact_mod_cast hf
  rw [Nat.cast_sub (show s ≤ b by omega)] at hf'
  rw [← Real.rpow_natCast q (r+k),← Real.rpow_mul_natCast hq₀.le,
    ← Real.rpow_natCast q (2*z+r),← Real.rpow_add hq₀,← Real.rpow_add hq₀,
    ← Real.rpow_add hq₀,← Real.rpow_mul_natCast hq₀.le]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  rw [Nat.cast_add (2*z+f+2*H+(b-s)-r),Nat.cast_sub (show r ≤ 2*z+f+2*H+(b-s) by omega)]
  push_cast
  rw [Nat.cast_sub (show s ≤ b by omega)]
  unfold rightRate
  linarith only [hf',a.margin,he]

end Sector

variable (a : Sector n z Y H c V₀ W.natDegree b k M₀ e)
include a

theorem fixed (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hd : h.natDegree ≤ n) (hrs : r+s < b) (hsk : s ≤ k) (J : M F s) :
    ‖∑ p ∈ modPairs z h, ∑ D : M F r, adjusted ψ Y H b k W h p J D‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-202*e-s) := by
  obtain ⟨d,f,K,hd',hf,hK,heq⟩ := a.lengths hrs hsk hd
  obtain ⟨hz,_,_,hb,_,hw',_⟩ := a.sizes
  have hk := a.small
  have hp := paired bud hr a.fit hψ ho hw hh hhw hw' hz hb a.cap hrs hsk hk hf hK heq J
  rw [sum_congr rfl (fun p h₁ => sum_congr rfl (fun D _ =>
    adjusted_eq hψ hw h₁ D J a.freq (by omega) hrs hsk a.fit.width hd' hf))]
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
    ‖adjustedSum ψ z Y H b k W h‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-200*e) := by
  let q := (Fintype.card F:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let A := (b:ℝ)+k+2*z+Y+c-202*e
  have hsum (r : ℕ) (_ : r ∈ range b) (s : ℕ) (hs : s ∈ range (min (k+1) (b-r))) :
      ‖∑ J : M F s, ∑ p ∈ modPairs z h, ∑ D : M F r,
        adjusted ψ Y H b k W h p J D‖ ≤ q^A := by
    have hlt := mem_range.mp hs
    refine (sum_monic _ _ (show 0 ≤ q^(A-s) by positivity) (fun J _ =>
      fixed a bud hr hψ ho hw hh hhw hd (by omega) (by omega) J)).trans_eq ?_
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

end DswBreach.Transfer
end
end

/- PatchBound -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Transfer
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}


variable (a : Sector n z Y H c V₀ W.natDegree b k M₀ e)

lemma patch_cost (bud : Budget F n e B) :
    (B:ℝ)+(B:ℝ)^3 ≤ (Fintype.card F:ℝ)^(4*e) := by
  let q := (Fintype.card F:ℝ)
  let x := q^e
  have hx : (B:ℝ) ≤ x := bud.bound
  have h3 : 3 ≤ x := bud.constant
  have ht : 1 ≤ x := by linarith
  rw [mul_comm (4:ℝ),← show ((4:ℕ):ℝ) = 4 by norm_num,Real.rpow_mul_natCast (by positivity)]
  apply le_trans (add_le_add (hx.trans (le_self_pow₀ ht (by decide : (3:ℕ) ≠ 0)))
    (pow_le_pow_left₀ (by positivity) hx 3))
  rw [← two_mul,pow_succ _ 3,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by change 2 ≤ x;linarith) (by positivity)

include a

omit [Fintype F] in
lemma shift_length (he : 1 ≤ e) :
    ∃ σ : ℕ, σ+2*H+k ≤ V₀ ∧ σ+W.natDegree+H+2*k+1 ≤ z ∧
      (V₀:ℝ)+210*e ≤ σ+c := by
  let u := ⌈210*e⌉₊
  have hu : 210*e ≤ u := Nat.le_ceil _
  have ht : (u:ℝ) < 210*e+1 := Nat.ceil_lt_add_one (by linarith)
  have hx := a.order
  have h1 : u+2*H+k ≤ c := by
    exact_mod_cast (show (u:ℝ)+2*H+k ≤ c by linarith only [a.extra,ht,he])
  have h2 : V₀+u+W.natDegree+H+2*k+1 ≤ z+c := by
    exact_mod_cast (show (V₀:ℝ)+u+W.natDegree+H+2*k+1 ≤ z+c by
      linarith only [a.shift,ht,he])
  refine ⟨V₀+u-c,by omega,by omega,?_⟩
  rw [Nat.cast_sub (by omega : c ≤ V₀+u),Nat.cast_add]
  linarith only [hu]

lemma detected_bound (bud : Budget F n e B) (hψ : ψ ≠ 1) (hw : W.Monic)
    (hh : h ≠ 0) (hd : h.natDegree ≤ n) {b' : ℕ} (hb' : b' ≤ b) :
    ‖Duplicates.total ψ z Y H b' k W h (modPairs z h)‖ ≤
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
    (modPairs z h) hw (by omega) (by omega) (by omega) (by omega) hh bud.loss (by omega)
    hψ (by omega) h₂)
  apply le_trans (mul_le_mul_of_nonneg_right (patch_cost bud) (by positivity))
  rw [← Real.rpow_natCast _ (k+b'+(v+2*z+Y-σ)),← Real.rpow_add (zero_lt_one.trans hq)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  have h5 : ((k+b'+(v+2*z+Y-σ):ℕ):ℝ)+σ = (k:ℝ)+b+V₀+2*z+Y := by exact_mod_cast h₄
  linarith only [h5,h₃,bud.unit]

theorem main_bound (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n) :
    ‖mainTerm ψ z Y H b k W h‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-198*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  let q : ℝ := Fintype.card F
  let m := (b:ℝ)+k+2*z+Y+c-200*e
  rw [split_main,patch_total hψ hw]
  apply le_trans (norm_add_le ..)
  apply le_trans (add_le_add (adjusted_bound a bud hr hψ ho hw hh hhw hd)
    ((norm_sub_le ..).trans (add_le_add (detected_bound a bud hψ hw hh hd le_rfl)
      (detected_bound a bud hψ hw hh hd (Nat.zero_le _)))))
  change q^m+(q^m+q^m) ≤ _
  rw [show q^m+(q^m+q^m) = 3*q^m by ring]
  apply le_trans (mul_le_mul_of_nonneg_right bud.constant (by unfold q;positivity))
  unfold q
  rw [← Real.rpow_add (zero_lt_one.trans hq)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  unfold m
  linarith only [bud.unit]

end DswBreach.Transfer
end
end

/- Energy -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Transfer
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}


variable (a : Sector n z Y H c V₀ W.natDegree b k M₀ e)

/- The positive summation and the lift below follow Cusp.Wide and Smooth in the earlier
   DswBreachCut worktree, using the revised diagonal in ShortProduct. -/
lemma absorb_positive {z Y H V c w e b k q E D Z M : ℝ}
    (hdiag : z+Y+(V+(k+1))+H+1000*e ≤ 2*z+Y+c)
    (hzero : 2*z+2*H+Y+w+1000*e ≤ b+2*z+Y+c) (he : 1 ≤ e)
    (hq : 1 < q) (h₃ : 3 ≤ q^e) (hd : D ≤ q^(3*e))
    (hz : Z ≤ q^(2*z+2*H+Y+w+2*e)) (hm : M ≤ q^(b+k+2*z+Y+c-198*e))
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
theorem energy_estimate (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n) :
    energy ψ z Y H V₀ W h ≤ (Fintype.card F:ℝ)^(2*(z:ℝ)+Y+c-2*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hD : (B:ℝ)*(1+(B:ℝ)) ≤ (Fintype.card F:ℝ)^(3*e) := by
    let x := (Fintype.card F:ℝ)^e
    have ht : 3 ≤ x := bud.constant
    rw [mul_comm 3,← show ((3:ℕ):ℝ) = 3 by norm_num,Real.rpow_mul_natCast (by positivity)]
    change _ ≤ x^3
    have hx : (B:ℝ) ≤ x := bud.bound
    apply (mul_le_mul hx (add_le_add le_rfl hx) (by positivity) (by linarith)).trans
    rw [pow_succ,mul_comm x]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  refine absorb_positive a.diagonal a.zero bud.unit hq bud.constant hD
    (central_bound hψ hw hh bud hd a.sizes.1 a.short.le Y)
    (main_bound a bud hr hψ ho hw hh hhw hd) ?_
  have hs := a.sizes
  have hm := a.dual
  have hl := a.low
  have hk := a.small
  have ht := ShortProduct.energy_bound hw hψ bud a.pos a.short (by omega : k < z)
    a.wide (by omega) (by omega) (show b+V₀+(k+1) = 2*z+Y+W.natDegree by omega) h
  rw [pow_add _ k,mul_left_comm] at ht
  simpa only [Real.rpow_natCast,← Nat.cast_one (R := ℝ),← Nat.cast_add] using ht

def outer (Y c : ℕ) (W h : F[X]) : Finset (M F Y × M F c) :=
  (univ.filter (fun U : M F Y => IsCoprime U.val (h*W))) ×ˢ univ

theorem lift_energy (ψ : AddChar F ℂ) (z Y H c : ℕ) {W T h : F[X]} (hm : T.Monic)
    (g : M F Y × M F c → ℂ) (hg : ∀ i ∈ outer Y c W h, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ outer Y c W h, g i * response ψ z H W h i.1.val (T*i.2.val)‖^2 ≤
      (Fintype.card F:ℝ)^(Y+c) * energy ψ z Y H (T.natDegree+c) W h := by
  apply (weighted_cauchy _ _ _ hg).trans
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [outer,card_product,card_univ,card_M,Nat.cast_mul,Nat.cast_pow,pow_add]
    have ht := card_le_univ (univ.filter (fun U : M F Y => IsCoprime U.val (h*W)))
    rw [card_M] at ht
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  · rw [outer,energy,sum_product]
    exact sum_le_sum fun U _ => sum_monic_expand (c := c) hm
      (fun x => ‖response ψ z H W h U.val x‖^2) (fun _ => sq_nonneg _)


theorem amplitude_estimate {T : F[X]}
    (ha : Sector n z Y H c (T.natDegree+c) W.natDegree b k M₀ e)
    (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n)
    (ht : T.Monic) (g : M F Y × M F c → ℂ) (hg : ∀ i ∈ outer Y c W h, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ outer Y c W h, g i * response ψ z H W h i.1.val (T*i.2.val)‖ ≤
      (Fintype.card F:ℝ)^(-e) * (Fintype.card F:ℝ)^(z+Y+c) := by
  have hv := energy_estimate ha bud hr hψ ho hw hh hhw hd
  have hp : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_sq_le_sq _ (by positivity)
  apply (lift_energy ψ z Y H c ht g hg).trans
  apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq
  rw [← Real.rpow_natCast _ (Y+c),← Real.rpow_natCast _ (z+Y+c),← Real.rpow_add hp,
    ← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
  congr 1
  push_cast
  ring

end DswBreach.Transfer
end
end

/- Zones -/
section
noncomputable section
namespace DswBreach.Zone
open DswBreach.Switch DswBreach.Transfer
variable {n u v g t H δ k M z Y c b w l E x : ℕ} {e : ℝ}

structure Region (n u v E : ℕ) : Prop where
  pos : 1 ≤ E
  gap : u+100000000*E ≤ v
  short : 5*v+2*u+100000000*E ≤ 3*n
  breach : 9*n+100000000*E ≤ 14*u+8*v
  wide : 3*n+100000000*E ≤ u+6*v

structure Interval (n t g E : ℕ) : Prop where
  pos : 1 ≤ E
  gap : 100000000*E ≤ g
  span : 3*g+10000000*E ≤ t
  room : 11*t+3*g+10000000*E ≤ 2*n

theorem Region.interval (h : Region n u v E) :
    ∃ t g, u+t+v = n ∧ v = u+g ∧ Interval n t g E := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  refine ⟨n-u-v,v-u,by omega,by omega,h0,by omega,by omega,by omega⟩

structure Span (n t g H δ E : ℕ) extends Interval n t g E where
  high : H ≤ t+E
  low : t ≤ H+2*g+10000*E
  lower : g ≤ δ+10000*E
  upper : 2*δ ≤ t+g+10000*E

def length (δ g : ℕ) := min (7*δ/15) (2*g/3)

def saving (n H δ k E : ℕ) :=
  min (n-(4*H+3*δ+2000*E)) ((n-(4*H+2*δ+3*k+5000*E))/2)

structure Width (δ g k : ℕ) : Prop where
  high : 15*k ≤ 7*δ
  small : 3*k ≤ 2*g
  main : 7*δ ≤ 15*k+14 ∨ 2*g ≤ 3*k+2

theorem width (δ g : ℕ) : Width δ g (length δ g) := by
  unfold length
  constructor <;> omega

structure Target (n H δ k E M : ℕ) : Prop where
  left : M+4*H+3*δ+2000*E ≤ n
  right : 2*M+4*H+2*δ+3*k+5000*E ≤ n
  near : n ≤ M+4*H+3*δ+2000*E ∨ n ≤ 2*M+4*H+2*δ+3*k+5000*E+1

theorem target (ha : Span n t g H δ E) (hw : Width δ g k) :
    Target n H δ k E (saving n H δ k E) := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  unfold saving
  constructor <;> omega

variable (ha : Span n t g H δ E) (hw : Width δ g k) (hm : Target n H δ k E M)
include ha hw hm

theorem spread (hx : x+k ≤ g+E) : 4*x ≤ δ+M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem first (hx : x+k ≤ g+E) : 12*x+δ ≤ 2*H+3*M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem second (hx : x+k ≤ g+E) : 14*x+3*δ ≤ 4*H+3*M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem point (hx : x+k ≤ g+E) : 5*x ≤ δ+2*M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem size (hx : x+k ≤ g+E) : δ+x ≤ H+M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem layout (hx : x+k ≤ g+E) : Ledger.Layout H δ x M := by
  refine ⟨spread ha hw hm hx,first ha hw hm hx,second ha hw hm hx,point ha hw hm hx,?_⟩
  have := ha.low
  have := ha.span
  omega

end DswBreach.Zone
end
end

/- Bands -/
section
noncomputable section
namespace DswBreach.Zone
open DswBreach.Switch DswBreach.Transfer
variable {n u v g t H δ k M z Y c b w l E x : ℕ} {e : ℝ}

structure Raw (n z Y H c v w b k M E : ℕ) : Prop where
  short : H < z
  pos : 0 < H
  dual : b+k+1+v = 2*z+Y+w
  relation : z+Y+w+v = n+H
  freq : b ≤ Y
  cap : H+b ≤ 2*z
  fit : Low.Fit z H b M
  small : 2*k+1 ≤ z
  low : b ≤ H+z
  order : c ≤ v
  wide : H ≤ v+(k+1)
  diagonal : z+Y+(v+(k+1))+H+1000*E ≤ 2*z+Y+c
  zero : 2*z+2*H+Y+w+1000*E ≤ b+2*z+Y+c
  margin : M+z+3*H+n+1000*E ≤ 2*Y+2*c
  margin' : 2*M+n+1+3*k+6*H+2*n+2000*E ≤ 4*Y+4*c+2*z
  extra : 2*H+k+1000*E ≤ c
  shift : v+w+H+2*k+1+1000*E ≤ z+c

lemma Raw.sector (a : Raw n z Y H c v w b k M E) (he : e ≤ E) :
    Sector n z Y H c v w b k M e := by
  refine ⟨a.short,a.pos,a.dual,a.relation,a.freq,a.cap,a.fit,a.small,a.low,a.order,a.wide,
    ?_,?_,?_,?_,?_⟩
  · have h := Nat.cast_le (α := ℝ) |>.mpr a.diagonal
    push_cast at h
    linarith only [h,he]
  · have h := Nat.cast_le (α := ℝ) |>.mpr a.zero
    push_cast at h
    linarith only [h,he]
  · rw [← le_sub_iff_add_le,← le_sub_iff_add_le',max_le_iff]
    have h := Nat.cast_le (α := ℝ) |>.mpr a.margin
    have h' := Nat.cast_le (α := ℝ) |>.mpr a.margin'
    push_cast at h h'
    constructor <;> linarith only [h,h',he]
  · have h := Nat.cast_le (α := ℝ) |>.mpr a.extra
    push_cast at h
    linarith only [h,he]
  have h := Nat.cast_le (α := ℝ) |>.mpr a.shift
  push_cast at h
  linarith only [h,he]

structure Slot (n u v z Y H c w E : ℕ) : Prop where
  region : Region n u v E
  left : w ≤ E
  right : v+c ≤ n ∧ n ≤ v+c+E
  phase : z+Y+w+(n-v) = n+H
  scale : z+Y = n-u ∧ n ≤ z+2*u+5000*E ∧
      2*z+4*u+2*v ≤ 3*n+10000*E ∨
    Y = u ∧ n ≤ z+2*v+10000*E ∧ z+2*u ≤ n

theorem Slot.span (a : Slot n u v z Y H c w E) :
    ∃ t g δ, u+t+v = n ∧ v = u+g ∧ z = H+δ ∧ Span n t g H δ E := by
  obtain ⟨t,g,hs,hg,ha⟩ := a.region.interval
  obtain ⟨h1,h2,h3,h4⟩ := ha
  obtain ⟨_,hw,hc,h5,h6⟩ := a
  refine ⟨t,g,z-H,hs,hg,by omega,⟨h1,h2,h3,h4⟩,?_,?_,?_,?_⟩ <;> omega


end DswBreach.Zone
end
end

/- BandFit -/
section
noncomputable section
namespace DswBreach.Zone
open DswBreach.Switch DswBreach.Transfer
variable {n u v g t H δ k M z Y c b w l E x : ℕ} {e : ℝ}

theorem raw_of_lengths {V : ℕ} (hu : u+t+v = n) (hv : v = u+g) (hz : z = H+δ)
    (hA : Span n t g H δ E) (hw : Width δ g k) (hm : Target n H δ k E M)
    (h0 : w ≤ E) (hp : z+Y+w+V = n+H) (hV : V+v = n) (hr : c ≤ V ∧ V ≤ c+E) :
    ∃ b, Raw n z Y H c V w b k M E := by
  have h1 := hA.span
  have h2 := hA.room
  have h3 := hA.lower
  have h4 := hA.upper
  have h5 := hA.high
  have h6 := hA.low
  have h7 := hw.high
  have h8 := hw.small
  have h15 : 1000000*E ≤ k := by have := hw.main;have := hA.gap;omega
  have h9 := hA.gap
  have h10 := hA.pos
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (by omega : k+1+V ≤ 2*z+Y+w)
  have he : b+k+1+V = 2*z+Y+w := by omega
  clear hb
  have hx : b-z+k ≤ g+E := by omega
  have h11 := size hA hw hm hx
  have h12 := hm.left
  have h13 := hm.right
  have h14 := layout hA hw hm hx
  rw [show δ = z-H by omega] at h14
  refine ⟨b,?_,?_,he,hp,?_,?_,⟨?_,?_,?_,h14⟩,?_,?_,hr.1,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem Slot.choose (a : Slot n u v z Y H c w E) :
    ∃ b k M, Raw n z Y H c (n-v) w b k M E := by
  obtain ⟨t,g,δ,hu,hv,hz,hA⟩ := a.span
  have hr := a.right
  obtain ⟨b,hb⟩ := raw_of_lengths (c := c) hu hv hz hA (width δ g) (target hA (width δ g)) a.left
    a.phase (by omega) (by omega)
  exact ⟨b,_,_,hb⟩

end DswBreach.Zone
end
end

/- ProgressionEstimate -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Transfer
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}


open Filter Zone
variable {T : F[X]} {u v E : ℕ} {η : ℝ}

/- Centered count in the conventions of the earlier DswBreachCut.SmoothCount. -/
def centered (z H d : ℕ) (W h U B : F[X]) : ℂ :=
  ∑ P ∈ primes z h,
    ((Fintype.card F:ℂ)^H *
      (∑ E : M F d, if P.val*U*W ∣ B*E.val-h then (1:ℂ) else 0) -
      if IsCoprime B (P.val*U*W) then (1:ℂ) else 0)

lemma centered_eq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hf : 0 < H)
    (hm : W.Monic) (hw : IsCoprime h W) (hd : z+Y+W.natDegree = d+H)
    (U : M F Y) (hu : IsCoprime U.val (h*W)) (B : F[X]) :
    centered z H d W h U.val B = response ψ z H W h U.val B := by
  apply sum_congr rfl
  intro P hP
  have hp : IsCoprime P.val h := (mem_filter.mp hP).2.2
  have hu' := (IsCoprime.mul_right_iff.mp hu).1
  have hq := P.property.1.mul U.property.1
  have hn : (P.val*U.val*W).natDegree = d+H := by
    rw [hq.natDegree_mul hm,P.property.1.natDegree_mul U.property.1,P.property.2,U.property.2,hd]
  exact sub_eq_iff_eq_add'.mpr
    (column_complete hf hψ (hq.mul hm) hn ((hp.symm.mul_right hu'.symm).mul_right hw) B)

theorem progression (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v z Y H c E : ℕ} {W T h : F[X]},
      Slot n u v z Y H c W.natDegree E →
      η*n ≤ E → T.natDegree+c = n-v →
      T.Monic → W.Monic → h ≠ 0 → IsCoprime h W → h.natDegree ≤ n →
      ∀ g : M F Y × M F c → ℂ, (∀ i ∈ outer Y c W h, ‖g i‖ ≤ 1) →
        ‖∑ i ∈ outer Y c W h, g i * centered z H v W h i.1.val (T*i.2.val)‖ ≤
          (Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(z+Y+c) := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let ψ := AddChar.traceChar F (Complex.isPrimitiveRoot_exp p hp.ne_zero)
  have hψ : ψ ≠ 1 := AddChar.traceChar_ne_one _
  filter_upwards [estimates ho hψ η hη,eventually_budget F hη] with n hest hb
  intro u v z Y H c E W T h hs he hT ht hw hh hc hd g hg
  obtain ⟨B,bud⟩ := hb
  obtain ⟨b,k,M,hb⟩ := hs.choose
  have hr := hb.sector he
  have hdeg : z+Y+W.natDegree = v+H := by have := hs.phase;have := hs.right;omega
  rw [← hT] at hr
  have ha := amplitude_estimate hr bud hest.2 hψ ho hw hh hc hd ht g hg
  refine le_trans (le_of_eq (congrArg norm ?_)) ha
  refine sum_congr rfl fun i hi => congrArg (g i * ·) ?_
  exact centered_eq hψ hr.pos hw hc hdeg i.1 (mem_filter.mp (mem_product.mp hi).1).2 _

end DswBreach.Transfer
end
end
