import Conjectures.Goldbach.DswBreachCut.FlagTransfer

/- Coincidence -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {d : ℕ}

lemma same_base (hc : IsCoprime P D)
    {u c μ : F[X]} (hx : P ∣ x-u) (hz : P ∣ c-a*u) (hw : D ∣ μ-c)
    (s : Fin k → F) :
    P*(D*X^k) ∣ place P D a μ x s - (c*X^k + a*PP k 1 s) := by
  have h : P ∣ a*x-c := by
    rw [show a*x-c = a*(x-u)-(c-a*u) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) hz
  unfold place
  rw [add_sub_add_right_eq_sub, ← sub_mul, ← mul_assoc]
  exact mul_dvd_mul (crt_value hc h hw) dvd_rfl

lemma same_point (hm : N.Monic) (hc : IsCoprime P Q) {v : F[X]}
    (hp : P*N ∣ x-v) (hq : Q*N ∣ y-v) (w : F[X]) :
    (P*N ∣ x-w ∧ Q*N ∣ y-w) ↔ P*Q*N ∣ v-w := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have a₁ : P*N ∣ v-w := by simpa using dvd_sub h₁ hp
    have a₂ : Q*N ∣ v-w := by simpa using dvd_sub h₂ hq
    obtain ⟨a,ha⟩ := dvd_trans (dvd_mul_left N P) a₁
    rw [ha, mul_comm N, mul_dvd_mul_iff_right hm.ne_zero] at a₁ a₂ ⊢
    exact hc.mul_dvd a₁ a₂
  intro h
  have hp' : P*N ∣ P*Q*N := mul_dvd_mul (dvd_mul_right P Q) dvd_rfl
  have hq' : Q*N ∣ P*Q*N := mul_dvd_mul (dvd_mul_left Q P) dvd_rfl
  exact ⟨by simpa using dvd_add hp (hp'.trans h),by simpa using dvd_add hq (hq'.trans h)⟩

lemma short_class (hm : N.Monic) (hd : d ≤ N.natDegree)
    {p : F[X]} (hp : p ∈ V F d) :
    N ∣ x-p ↔ Polynomial.modByMonic x N = p := by
  have h := dvd_modByMonic_sub x N
  constructor
  · intro he
    have ha : N ∣ Polynomial.modByMonic x N-p := by simpa using dvd_add h he
    exact sub_eq_zero.mp (short_zero_of_dvd hm.ne_zero rfl
      ((V F _).sub_mem (small_mod hm rfl x) (LT_mono hd hp)) ha)
  intro he
  rw [← he]
  exact dvd_sub_comm.mp h

variable [Fintype F]

lemma short_sum (hm : N.Monic) (hd : d = N.natDegree-H)
    (v : F[X]) (c : ℂ) :
    (∑ w : V F d, if N ∣ v-(X^d+w.val) then c else 0) =
      if Mark N H v then c else 0 := by
  subst d
  simp_rw [← sub_sub, short_class hm (Nat.sub_le N.natDegree H) (Subtype.property _)]
  unfold Mark
  split
  · rename_i h
    rw [sum_eq_single (⟨_,h⟩ : V F (N.natDegree-H)), ite_eq_left rfl]
    · intro w _ hw
      exact ite_eq_right (fun he => hw (Subtype.ext he.symm))
    simp
  rename_i h
  refine sum_eq_zero fun w _ => ite_eq_right ?_
  intro he
  apply h
  rw [he]
  exact w.property


def hit (H : ℕ) (P D a μ x : F[X]) (s : Fin k → F) (w : V F d) : ℂ :=
  if P*(D*X^k) ∣ place P D a μ x s-(X^d+w.val) then (Fintype.card F:ℂ)^H else 0

lemma joint_hit (hp : P ∈ M F z) (hq : Q ∈ M F z) (hc : IsCoprime P Q)
    (hd : D.Monic) (hr : D.natDegree = r) (hg : IsCoprime (P*Q) D)
    {u μ l : F[X]} (hw : D ∣ μ-(a*u+P*Q*l)) (hx : P ∣ x-u) (hy : Q ∣ y-u)
    (v : Fin k → F) (h : d = z+r+k-H) :
    (∑ w : V F d, hit H P D a μ x v w * conj (hit H Q D a μ y v w)) =
      if Mark (P*Q*(D*X^k)) (z+H) ((a*u+P*Q*l)*X^k + a*PP k 1 v)
      then (Fintype.card F:ℂ)^H * (Fintype.card F:ℂ)^H else 0 := by
  have e₁ : P ∣ a*u+P*Q*l-a*u := by rw [add_sub_cancel_left,mul_assoc];exact dvd_mul_right _ _
  have e₂ : Q ∣ a*u+P*Q*l-a*u := by
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have e := same_point (hd.mul (monic_X_pow k)) hc
    (same_base (hg.of_isCoprime_of_dvd_left (dvd_mul_right _ _)) hx e₁ hw v)
    (same_base (hg.of_isCoprime_of_dvd_left (dvd_mul_left _ _)) hy e₂ hw v)
  have hm := (hp.1.mul hq.1).mul (hd.mul (monic_X_pow k))
  have hh : d = (P*Q*(D*X^k)).natDegree-(z+H) := by
    rw [natDegree_mul (hp.1.mul hq.1).ne_zero (hd.mul (monic_X_pow k)).ne_zero,
      prod_deg hp hq,natDegree_mul hd.ne_zero (monic_X_pow k).ne_zero,natDegree_X_pow,hr]
    omega
  rw [← short_sum hm hh]
  refine sum_congr rfl fun w _ => ?_
  rw [← e]
  unfold hit
  split_ifs <;> simp_all only [map_zero,map_pow,map_natCast,zero_mul,mul_zero] <;> tauto


lemma common_scale (hψ : ψ ≠ 1) (hm : N.Monic)
    (hh : 0 < H) (hn : z+H ≤ N.natDegree) (x : F[X]) :
    (if Mark N (z+H) x then (Fintype.card F:ℂ)^H * (Fintype.card F:ℂ)^H else 0) =
    (Fintype.card F:ℂ)^H / (Fintype.card F:ℂ)^z *
      ∑ t : V F (z+H), ψ (-(t.val.coeff (z+H-1))) * residueChar F ψ N (t.val*x) := by
  simp_rw [mul_comm _ x]
  rw [mark_sum hψ hm (by omega) hn]
  split
  · rw [pow_add,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero z (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  rw [mul_zero]

lemma common_sum (hψ : ψ ≠ 1) (hp : P ∈ M F z) (hq : Q ∈ M F z)
    (hc : IsCoprime P Q) (hd : D.Monic) (hg : IsCoprime (P*Q) D)
    (hr : D.natDegree = r) (ht : r < b) (hh : 0 < H) (_hz : H ≤ z+r+k)
    (h : f+2*r+1 = z+H+b) (hf : f = 2*z+k) (hf₀ : 0 < f)
    (ha : a ∈ V F (b-r)) {u : F[X]} (hx : P ∣ x-u) (hy : Q ∣ y-u)
    (v : Fin k → F) (w : Fin f → F)
    (he : (u*X^k+PP k 1 v)*X^(2*z)-P*Q*PP f 1 w ∈ V F (2*z)) :
    (∑ μ : V F r, ∑ i : V F (z+r+k-H),
      hit H P D a μ.val x v i * conj (hit H Q D a μ.val y v i)) =
      (Fintype.card F:ℂ)^r * ((Fintype.card F:ℂ)^H / (Fintype.card F:ℂ)^z *
      ∑ t : V F (z+H), ψ (-(t.val.coeff (z+H-1))) *
        (if D ∣ t.val then evalHead ψ (a*(t.val / D)) w else 0)) := by
  obtain ⟨e,he'⟩ := residue_bij hd hr hg (a*u)
  have hn : z+H ≤ (P*Q*(D*X^k)).natDegree := by
    rw [natDegree_mul (hp.1.mul hq.1).ne_zero (hd.mul (monic_X_pow k)).ne_zero,
      prod_deg hp hq,natDegree_mul hd.ne_zero (monic_X_pow k).ne_zero,natDegree_X_pow,hr]
    omega
  rw [← Equiv.sum_comp e]
  simp_rw [joint_hit hp hq hc hd hr hg (he' _) hx hy v rfl,
    common_scale hψ ((hp.1.mul hq.1).mul (hd.mul (monic_X_pow k))) hh hn,
    phase_tail (hp.1.mul hq.1) (prod_deg hp hq) hd hr ht hh h hf ha (Subtype.property _) u _ v w he]
  rw [← mul_sum,sum_comm,mul_left_comm _ (_ / _)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum,mul_left_comm _ (ψ _),lift_divisor hψ hd hr hf₀]

end DswBreach.Flags
end
end

/- Corrected -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable [Fintype F] {d : ℕ}

def correction (ψ : AddChar F ℂ) (D : F[X]) (z H b f : ℕ) (w : Fin f → F) : ℂ :=
  ∑ a ∈ frequencies F (b-D.natDegree), (Fintype.card F:ℂ)^H / (Fintype.card F:ℂ)^z *
    ∑ t : V F (z+H), ψ (-(t.val.coeff (z+H-1))) *
      (if D ∣ t.val then evalHead ψ (a.val*(t.val / D)) w else 0)

def effective (ψ : AddChar F ℂ) (P Q D : F[X]) (z H b f : ℕ) (w : Fin f → F) :=
  weight ψ P Q D H b f w - correction ψ D z H b f w

abbrev Index (F : Type) [Field F] (b r d : ℕ) :=
  (V F (b-r) × V F r) × Option (V F d)

def indices (F : Type) [Field F] [Fintype F] (b r d : ℕ) : Finset (Index F b r d) :=
  testSet F b r ×ˢ univ

def coeffSign (F : Type) [Field F] [Fintype F] (b r d : ℕ) (i : Index F b r d) : ℝ :=
  if i.2 = none then scalar F b r i.1 else -scalar F b r i.1

def component (ψ : AddChar F ℂ) (D : F[X]) (b r H d : ℕ) (P : F[X])
    (s : Fin k → F) (i : Index F b r d) (x : V F z) :=
  match i.2 with
  | none => signal ψ D b r H P s i.1 x
  | some w => hit H P D i.1.1.val i.1.2.val x.val s w

lemma signed_vectors (P Q D : F[X]) (ψ : AddChar F ℂ) (b r H d : ℕ) (i : Slot F z k) :
    vectors (indices F b r d) (coeffSign F b r d) (component ψ D b r H d) P Q i =
    vectors (testSet F b r) (scalar F b r) (signal ψ D b r H) P Q i -
    ∑ j ∈ testSet F b r, (scalar F b r j:ℂ) * ∑ w : V F d,
      hit H P D j.1.val j.2.val i.2.1.val i.1 w *
      conj (hit H Q D j.1.val j.2.val i.2.2.val i.1 w) := by
  rw [vectors,tensor,indices,sum_product,vectors,tensor,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option]
  simp [coeffSign,component,neg_mul,mul_assoc,← mul_sum,sub_eq_add_neg]

lemma corrected_vectors (hψ : ψ ≠ 1) (hp : P ∈ M F z) (hq : Q ∈ M F z)
    (hc : IsCoprime P Q) (hd : D.Monic) (hg : IsCoprime (P*Q) D)
    (hr : D.natDegree = r) (ht : r < b) (hh : 0 < H) (hz : H ≤ z+r+k)
    (h : f+2*r+1 = z+H+b) (hf : f = 2*z+k) (hf₀ : 0 < f)
    (c : Coding P Q z k f) (i : Slot F z k) :
    effective ψ P Q D z H b f (c.idx i) =
      vectors (indices F b r (z+r+k-H)) (coeffSign F b r (z+r+k-H))
        (component ψ D b r H (z+r+k-H)) P Q i := by
  rw [effective,splits hψ hp hq hd hg hr ht hh h hf hf₀ c i,signed_vectors]
  congr 1
  rw [correction,hr,testSet,sum_product]
  refine sum_congr rfl fun a _ => ?_
  simp only [scalar,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,← mul_sum]
  have e := common_sum hψ hp hq hc hd hg hr ht hh hz h hf hf₀ a.property
    (c.fst i) (c.snd i) i.1 (c.idx i) (c.err i)
  unfold first second at e
  rw [e,inv_mul_cancel_left₀ (pow_ne_zero r (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]

theorem corrected_bound (hψ : ψ ≠ 1) (hd : D.Monic) (hr : D.natDegree = r) (ht : r < b)
    (hh : 0 < H) (hz : H ≤ z+r+k)
    (h : f+2*r+1 = z+H+b) (hf : f = 2*z+k) (hf₀ : 0 < f)
    (L : F[X]) (T : Finset F[X]) (E : Finset (F[X] × F[X])) (hE : E ⊆ T ×ˢ T)
    (hm : ∀ p ∈ E, p.1 ∈ M F z ∧ p.2 ∈ M F z ∧ IsCoprime p.1 p.2 ∧ IsCoprime (p.1*p.2) D) :
    (∑ p ∈ E, ‖leftGram (p.1*p.2*L) (effective ψ p.1 p.2 D z H b f)‖) ≤
      score (z := z) (k := k) L T (indices F b r (z+r+k-H))
        (coeffSign F b r (z+r+k-H)) (component ψ D b r H (z+r+k-H)) := by
  refine complete_upper L T _ _ _ E (fun p => effective ψ p.1 p.2 D z H b f) hf hE ?_ ?_
  · exact fun p hp => ⟨(hm p hp).1,(hm p hp).2.1,(hm p hp).2.2.1⟩
  intro p hp
  obtain ⟨h₁,h₂,hc,hg⟩ := hm p hp
  exact corrected_vectors hψ h₁ h₂ hc hd hg hr ht hh hz h hf hf₀

end DswBreach.Flags
end
end

/- MainCorrection -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Duplicates
open DswBreach.Flags OddTwin.Char3Prop26Final
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {C₁ h W : F[X]} {n m d Y B : ℕ}

lemma monic_source (hm : N.Monic) (hn : N.natDegree = d+(z+H))
    (hh : 0 < z+H) (hx : x ∈ V F N.natDegree) :
    Mark N (z+H) x ↔ x ∈ M F d := by
  rw [mem_M_iff_sub_X_pow_mem_V,Mark,hn,Nat.add_sub_cancel]
  have ht : x-X^d ∈ V F N.natDegree :=
    (V F _).sub_mem hx (by rw [mem_degreeLT,degree_X_pow,Nat.cast_lt,hn];omega)
  rw [(modByMonic_eq_self_iff hm).mpr (by rw [degree_eq_natDegree hm.ne_zero];exact mem_degreeLT.mp ht)]

def Qualifies (N C₁ h : F[X]) (d m : ℕ) (x y : F[X]) : Prop :=
  N ∣ x*y-h ∧ x ∈ M F d ∧ Polynomial.modByMonic (C₁*y) N ∈ V F m

variable [Fintype F]

def detected (ψ : AddChar F ℂ) (z H b : ℕ) (N C₁ h : F[X]) :=
  (Fintype.card F:ℂ)^H / (Fintype.card F:ℂ)^z *
  ∑ t : V F (z+H), ψ (-(t.val.coeff (z+H-1))) *
    ∑ ξ : V F b, determinant ψ N h t.val (C₁*ξ.val)

lemma detect_entry (hm : N.Monic) (hn : N.natDegree = d+(z+H)) (hb : N.natDegree = m+b)
    (hh : 0 < z+H) (hψ : ψ ≠ 1) (C₁ h : F[X]) (x y : V F N.natDegree) :
    (Fintype.card F:ℂ)^H / (Fintype.card F:ℂ)^z *
      (∑ t : V F (z+H), ψ (-(t.val.coeff (z+H-1))) *
        ∑ ξ : V F b, if N ∣ x.val*y.val-h then
          residueChar F ψ N (t.val*x.val+C₁*ξ.val*y.val) else 0) =
    if Qualifies N C₁ h d m x.val y.val then (Fintype.card F:ℂ)^(H+H+b) else 0 := by
  by_cases hd : N ∣ x.val*y.val-h
  · have he (t : V F (z+H)) (ξ : V F b) : t.val*x.val+C₁*ξ.val*y.val =
        x.val*t.val + C₁*y.val*ξ.val := by ring
    simp only [hd,ite_true,he,residueChar_add,← mul_sum,
      sum_V_residueChar_mul_eq_ite (show b ≤ m+b by omega) hψ hm hb,Nat.add_sub_cancel,
      ← mul_assoc,← sum_mul,mark_sum hψ hm hh (show z+H ≤ N.natDegree by omega),
      monic_source hm hn hh x.property,Qualifies,true_and]
    split_ifs <;> try tauto
    all_goals simp_all only [zero_mul,mul_zero]
    rw [pow_add _ z H,pow_add (Fintype.card F:ℂ) (H+H),pow_add _ H H,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero z (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  simp [Qualifies,hd]


def rows (N C₁ h : F[X]) (n d m : ℕ) :=
  (univ : Finset (V F n × V F n)).filter
    fun p => Qualifies N C₁ h d m p.2.val p.1.val

lemma detected_count (hm : N.Monic) (hn : N.natDegree = n)
    (hd : n = d+(z+H)) (hb : n = m+b) (hh : 0 < z+H) (hψ : ψ ≠ 1) (C₁ h : F[X]) :
    detected ψ z H b N C₁ h =
      ((rows N C₁ h n d m).card:ℂ) * (Fintype.card F:ℂ)^(H+H+b) := by
  subst n
  rw [detected,← nsmul_eq_mul,← sum_const,rows,sum_filter,Fintype.sum_prod_type]
  simp_rw [← detect_entry hm hd hb hh hψ C₁ h]
  simp only [determinant,mul_sum]
  rw [← sum_product']
  conv_lhs =>
    arg 2
    ext
    rw [← sum_product']
  rw [sum_comm]
  simp only [sum_product]

omit [Fintype F] in
lemma quotient_short (hm : N.Monic) (hc : C₁ ∈ M F k)
    (hy : y ∈ V F N.natDegree) :
    Polynomial.divByMonic (C₁*y) N ∈ V F k := by
  by_cases h : Polynomial.divByMonic (C₁*y) N = 0
  · rw [h];exact (V F _).zero_mem
  have he : N*(Polynomial.divByMonic (C₁*y) N) =
      C₁*y-Polynomial.modByMonic (C₁*y) N := by rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]
  have hv : N*(Polynomial.divByMonic (C₁*y) N) ∈ V F (k+N.natDegree) := by
    rw [he]
    refine (V F _).sub_mem ?_ (LT_mono (by omega) (small_mod hm rfl _))
    rw [mem_degreeLT,degree_mul,degree_eq_natDegree hc.1.ne_zero,hc.2,Nat.cast_add]
    exact WithBot.add_lt_add_left WithBot.coe_ne_bot (mem_degreeLT.mp hy)
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt (mul_ne_zero hm.ne_zero h),
    natDegree_mul hm.ne_zero h] at hv
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt h]
  omega

end DswBreach.Duplicates
end
end

/- DuplicateCount -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Duplicates
open DswBreach.Flags OddTwin.Char3Prop26Final
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {C₁ h W : F[X]} {n m d Y B : ℕ}

open FruitG1.Collapse
variable {I : Type} {L : I → F[X]} {i : I}

lemma fibre_upper {α β γ : Type} (S : Finset α) (T : Finset β)
    (f : α → β) (g : α → γ) (U : β → Finset γ) (B : ℕ)
    (hf : ∀ x ∈ S, f x ∈ T) (hg : ∀ x ∈ S, g x ∈ U (f x))
    (hi : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y → x = y)
    (hb : ∀ y ∈ T, (U y).card ≤ B) :
    S.card ≤ T.card * B := by
  have h : S.card ≤ (T.sigma fun y => U y).card := by
    refine card_le_card_of_injOn (fun x => ⟨f x,g x⟩) ?_ ?_
    · intro x hx
      exact mem_sigma.mpr ⟨hf x hx,hg x hx⟩
    intro x hx y hy h
    exact hi x hx y hy (congrArg Sigma.fst h) (congrArg (fun z => z.2) h)
  rw [card_sigma] at h
  exact h.trans (sum_le_card_nsmul _ _ _ hb)

abbrev Point (I F : Type) [Field F] (n : ℕ) := I × V F n × V F n

def res (L : I → F[X]) (C₁ : F[X]) (p : Point I F n) :=
  Polynomial.modByMonic (C₁*p.2.1.val) (L p.1)

def above (L : I → F[X]) (C₁ : F[X]) (p : Point I F n) :=
  Polynomial.divByMonic (C₁*p.2.1.val) (L p.1)

def remdet (L : I → F[X]) (C₁ h : F[X]) (p : Point I F n) :=
  p.2.2.val * res L C₁ p - h*C₁

lemma remdet_dvd {p : Point I F n} (hp : L p.1 ∣ p.2.2.val*p.2.1.val-h) :
    L p.1 ∣ remdet L C₁ h p := by
  have e : L p.1 ∣ res L C₁ p-C₁*p.2.1.val := dvd_modByMonic_sub _ _
  rw [remdet,show p.2.2.val * res L C₁ p - h*C₁ =
    p.2.2.val*(res L C₁ p-C₁*p.2.1.val)+C₁*(p.2.2.val*p.2.1.val-h) by ring]
  exact dvd_add (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_right hp _)

lemma point_inj (hc : C₁ ≠ 0) {p q : Point I F n} (hi : p.1 = q.1)
    (he : p.2.2.val = q.2.2.val) (hf : res L C₁ p = res L C₁ q)
    (hg : above L C₁ p = above L C₁ q) : p = q := by
  refine Prod.ext hi (Prod.ext (Subtype.ext (mul_left_cancel₀ hc ?_)) (Subtype.ext he))
  have hr (a : Point I F n) : C₁*a.2.1.val = res L C₁ a + L a.1*above L C₁ a := by
    rw [res,above,modByMonic_eq_sub_mul_div,sub_add_cancel]
  rw [hr p,hr q,hf,hg,hi]

variable [Fintype F]

def samples (S : Finset I) (L : I → F[X]) (C₁ h : F[X]) (n d m : ℕ) :=
  (S ×ˢ (univ : Finset (V F n × V F n))).filter
    fun p => Qualifies (L p.1) C₁ h d m p.2.2.val p.2.1.val

lemma valid {S : Finset I} {p : Point I F n} (hp : p ∈ samples S L C₁ h n d m) :
    p.1 ∈ S ∧ Qualifies (L p.1) C₁ h d m p.2.2.val p.2.1.val :=
  ⟨(mem_product.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩

def monics (F : Type) [Field F] [Fintype F] (d : ℕ) :=
  (univ : Finset (M F d)).image Subtype.val

lemma monics_card : (monics F d).card = Fintype.card F ^ d := by
  rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_M]

lemma high_mem {S : Finset I} {p : Point I F n}
    (hl : ∀ i ∈ S, L i ∈ M F n) (hc : C₁ ∈ M F k)
    (hp : p ∈ samples S L C₁ h n d m) : above L C₁ p ∈ box F k := by
  have e := hl _ (valid hp).1
  refine mem_box.mpr (quotient_short e.1 hc ?_)
  rw [e.2]
  exact p.2.1.property


variable {S : Finset I} {A t : ℕ}

lemma regular (hl : ∀ i ∈ S, L i ∈ M F n) (hc : C₁ ∈ M F k)
    (ht : d+m ≤ t) (hh : (h*C₁).natDegree ≤ t)
    (hb : ∀ w : F[X], w ≠ 0 → w.natDegree ≤ t → (S.filter fun i => L i ∣ w).card ≤ A) :
    ((samples S L C₁ h n d m).filter fun p => remdet L C₁ h p ≠ 0).card ≤
      (Fintype.card F^d * (Fintype.card F^m * Fintype.card F^k)) * A := by
  let f : Point I F n → F[X] × F[X] × F[X] :=
    fun p => (p.2.2.val,res L C₁ p,above L C₁ p)
  let U : F[X] × F[X] × F[X] → Finset I := fun j =>
    S.filter fun i => j.1*j.2.1-h*C₁ ≠ 0 ∧ L i ∣ j.1*j.2.1-h*C₁
  rw [← monics_card,← card_box F m,← card_box F k,← card_product,← card_product]
  refine fibre_upper _ _ f Prod.fst U _ ?_ ?_ ?_ ?_
  · intro p hp
    have e := (mem_filter.mp hp).1
    have ha := (valid e).2.2
    exact mem_product.mpr ⟨mem_image.mpr ⟨⟨_,ha.1⟩,mem_univ _,rfl⟩,
      mem_product.mpr ⟨mem_box.mpr ha.2,high_mem hl hc e⟩⟩
  · intro p hp
    obtain ⟨he,hn⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(valid he).1,hn,remdet_dvd (valid he).2.1⟩
  · intro p _ q _ he hi
    simp only [f,Prod.mk.injEq] at he
    exact point_inj hc.1.ne_zero hi he.1 he.2.1 he.2.2
  intro j hj
  obtain ⟨hx,hs⟩ := mem_product.mp hj
  obtain ⟨x,_,hx⟩ := mem_image.mp hx
  have hz := mem_box.mp (mem_product.mp hs).1
  by_cases he : j.1*j.2.1-h*C₁ = 0
  · simp [U,he]
  apply le_trans (b := (S.filter fun i => L i ∣ j.1*j.2.1-h*C₁).card)
  · refine card_le_card fun i hi => ?_
    obtain ⟨hm,_,hd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm,hd⟩
  apply hb _ he
  refine (natDegree_sub_le _ _).trans (max_le ?_ hh)
  refine natDegree_mul_le.trans (le_trans (Nat.add_le_add ?_ ?_) ht)
  · rw [← hx,x.property.2]
  by_cases h₀ : j.2.1 = 0
  · simp [h₀]
  exact ((natDegree_lt_iff_degree_lt h₀).mpr (mem_degreeLT.mp hz)).le

lemma exact_count (hl : ∀ i ∈ S, L i ∈ M F n) (hc : C₁ ∈ M F k) (hh : h ≠ 0)
    (hb : (monicDivisors (h*C₁)).card ≤ B) (d m : ℕ) :
    ((samples S L C₁ h n d m).filter fun p => remdet L C₁ h p = 0).card ≤
      B * (Fintype.card F^k * S.card) := by
  let f : Point I F n → F[X] × F[X] × I := fun p => (p.2.2.val,above L C₁ p,p.1)
  apply le_trans (b := ((monicDivisors (h*C₁)) ×ˢ (box F k ×ˢ S)).card)
  · refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨he,hn⟩ := mem_filter.mp hp
      have hd : p.2.2.val ∣ h*C₁ := ⟨res L C₁ p,(sub_eq_zero.mp hn).symm⟩
      exact mem_product.mpr ⟨(mem_monicDivisors_iff (mul_ne_zero hh hc.1.ne_zero)).mpr
        ⟨(valid he).2.2.1.1,hd⟩,mem_product.mpr ⟨high_mem hl hc he,(valid he).1⟩⟩
    intro p hp q hq he
    simp only [f,Prod.mk.injEq] at he
    refine point_inj hc.1.ne_zero he.2.2 he.1 ?_ he.2.1
    apply mul_left_cancel₀ (valid (mem_filter.mp hp).1).2.2.1.1.ne_zero
    calc
      _ = h*C₁ := sub_eq_zero.mp (mem_filter.mp hp).2
      _ = _ := by rw [he.1];exact (sub_eq_zero.mp (mem_filter.mp hq).2).symm
  rw [card_product,card_product,card_box]
  exact Nat.mul_le_mul_right _ hb


theorem sample_count (hl : ∀ i ∈ S, L i ∈ M F n) (hc : C₁ ∈ M F k)
    (ht : d+m ≤ t) (hh : (h*C₁).natDegree ≤ t) (hh₀ : h ≠ 0)
    (hB : (monicDivisors (h*C₁)).card ≤ B)
    (hb : ∀ w : F[X], w ≠ 0 → w.natDegree ≤ t → (S.filter fun i => L i ∣ w).card ≤ A) :
    (samples S L C₁ h n d m).card ≤
      B * (Fintype.card F^k * S.card) +
      (Fintype.card F^d * (Fintype.card F^m * Fintype.card F^k)) * A := by
  rw [← card_filter_add_card_filter_not (s := samples S L C₁ h n d m)
    (p := fun p => remdet L C₁ h p = 0)]
  exact Nat.add_le_add (exact_count hl hc hh₀ hB d m) (regular hl hc ht hh hb)

theorem sampled (hl : ∀ i ∈ S, L i ∈ M F n)
    (hd : n = d+(z+H)) (hb : n = m+b) (hh : 0 < z+H) (hψ : ψ ≠ 1) (C₁ h : F[X]) :
    (∑ i ∈ S, detected ψ z H b (L i) C₁ h) =
      ((samples S L C₁ h n d m).card:ℂ) * (Fintype.card F:ℂ)^(H+H+b) := by
  rw [← nsmul_eq_mul,← sum_const,samples,sum_filter,sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [detected_count (hl i hi).1 (hl i hi).2 hd hb hh hψ,← nsmul_eq_mul,← sum_const,
    rows,sum_filter]

end DswBreach.Duplicates
end
end

/- TripleBound -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Duplicates
open DswBreach.Flags OddTwin.Char3Prop26Final
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {C₁ h W : F[X]} {n m d Y B : ℕ}

open FruitG1.Collapse
variable [Fintype F] {t : ℕ}

abbrev Triple (F : Type) [Field F] (z Y : ℕ) := (M F z × M F z) × M F Y

def level (W : F[X]) (p : Triple F z Y) :=
  p.1.1.val * p.1.2.val * W * p.2.val

omit [Fintype F] in
lemma level_degree (hw : W.Monic) (p : Triple F z Y) :
    level W p ∈ M F (2*z+W.natDegree+Y) := by
  have hp := p.1.1.property.1
  have hq := p.1.2.property.1
  have hu := p.2.property.1
  refine ⟨((hp.mul hq).mul hw).mul hu,?_⟩
  rw [level,((hp.mul hq).mul hw).natDegree_mul hu,(hp.mul hq).natDegree_mul hw,
    prod_deg p.1.1.property p.1.2.property,p.2.property.2]

lemma triple_dvd (S : Finset (Triple F z Y)) (hb : lossAt F t B)
    (w : F[X]) (hn : w ≠ 0) (ht : w.natDegree ≤ t) :
    (S.filter fun i => level W i ∣ w).card ≤ B^3 := by
  let f : Triple F z Y → F[X] × F[X] × F[X] := fun p => (p.1.1.val,p.1.2.val,p.2.val)
  let D := monicDivisors w
  apply le_trans (b := (D ×ˢ (D ×ˢ D)).card)
  · refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      have hd := (mem_filter.mp hp).2
      have he (x : F[X]) (hx : x.Monic) (h : x ∣ p.1.1.val * p.1.2.val) : x ∈ D :=
        (mem_monicDivisors_iff hn).mpr ⟨hx,(dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h W) _).trans hd⟩
      exact mem_product.mpr ⟨he _ p.1.1.property.1 (dvd_mul_right _ _),
        mem_product.mpr ⟨he _ p.1.2.property.1 (dvd_mul_left _ _),
        (mem_monicDivisors_iff hn).mpr ⟨p.2.property.1,(dvd_mul_left _ _).trans hd⟩⟩⟩
    intro p _ q _ he
    simp only [f,Prod.mk.injEq] at he
    exact Prod.ext (Prod.ext (Subtype.ext he.1) (Subtype.ext he.2.1)) (Subtype.ext he.2.2)
  rw [card_product,card_product,← mul_assoc,← sq,← pow_succ]
  exact Nat.pow_le_pow_left (hb w hn ht) _

lemma triple_total (S : Finset (Triple F z Y)) :
    S.card ≤ Fintype.card F^(2*z+Y) := by
  have h := card_le_univ S
  rw [Fintype.card_prod,Fintype.card_prod,card_M,card_M,← pow_add,← pow_add,← two_mul] at h
  exact h

lemma triple_sum (S : Finset (Triple F z Y)) (hw : W.Monic) (hc : C₁ ∈ M F k)
    (hD : 2*z+W.natDegree+Y = d+(z+H)) (hM : 2*z+W.natDegree+Y = m+b)
    (ht : d+m ≤ t) (hh : (h*C₁).natDegree ≤ t) (hh₀ : h ≠ 0)
    (hb : lossAt F t B) (hH : 0 < z+H) (hψ : ψ ≠ 1) :
    ‖∑ p ∈ S, detected ψ z H b (level W p) C₁ h‖ ≤
      ((B:ℝ) * (Fintype.card F:ℝ)^(k+2*z+Y) +
       (Fintype.card F:ℝ)^(d+(m+k)) * (B:ℝ)^3) * (Fintype.card F:ℝ)^(H+H+b) := by
  have hl := fun p (_ : p ∈ S) => level_degree hw p
  have he := sample_count hl hc ht hh hh₀ (hb _ (mul_ne_zero hh₀ hc.1.ne_zero) hh)
    (triple_dvd (W := W) S hb)
  rw [sampled hl hD hM hH hψ,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hm := Nat.add_le_add_right (Nat.mul_le_mul_left B
    (Nat.mul_le_mul_left (Fintype.card F ^ k) (triple_total S)))
    ((Fintype.card F^d * (Fintype.card F^m * Fintype.card F^k)) * B^3)
  rw [Nat.add_assoc k, pow_add _ k, pow_add _ d, pow_add _ m]
  exact_mod_cast he.trans hm


def total (ψ : AddChar F ℂ) (z Y H b k : ℕ) (W h : F[X]) (E : Finset (M F z × M F z)) :=
  ∑ C : M F k, ∑ p ∈ E, ∑ U : M F Y,
    detected ψ z H b (p.1.val*p.2.val*W*U.val) C.val h

theorem average_bound {σ v : ℕ} (E : Finset (M F z × M F z))
    (hw : W.Monic) (hD : 2*z+W.natDegree+Y = d+(z+H))
    (hM : 2*z+W.natDegree+Y = (v+k+1)+b)
    (ht : d+(v+k+1) ≤ t) (hh : h.natDegree+k ≤ t) (hh₀ : h ≠ 0)
    (hb : lossAt F t B) (hH : 0 < z+H) (hψ : ψ ≠ 1)
    (h₁ : σ+2*H+k ≤ v) (h₂ : σ+W.natDegree+H+2*k+1 ≤ z) :
    ‖total ψ z Y H b k W h E‖ ≤
      ((B:ℝ) + (B:ℝ)^3) * (Fintype.card F:ℝ)^(k+b+(v+2*z+Y-σ)) := by
  let q := (Fintype.card F:ℝ)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr (Nat.succ_le_of_lt Fintype.card_pos)
  let e := b+(v+2*z+Y-σ)
  let S := E ×ˢ (univ : Finset (M F Y))
  have hsingle (C : M F k) :
      ‖∑ p ∈ S, detected ψ z H b (level W p) C.val h‖ ≤ ((B:ℝ) + (B:ℝ)^3) * q^e := by
    have hf : (h*C.val).natDegree ≤ t :=
      natDegree_mul_le.trans (by rw [C.property.2];exact hh)
    apply (triple_sum S hw C.property hD hM ht hf hh₀ hb hH hψ).trans
    rw [add_mul,add_mul,mul_assoc,← pow_add,mul_comm _ ((B:ℝ)^3),
      mul_assoc,← pow_add]
    unfold q e
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity))
  unfold total
  apply (norm_sum_le _ _).trans
  have hp (C : M F k) := hsingle C
  simp only [S,sum_product,level] at hp
  apply (sum_le_sum (fun C _ => hp C)).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,card_M,Nat.cast_pow,Nat.add_assoc k,
    pow_add _ k,mul_left_comm]

end DswBreach.Duplicates
end
end
