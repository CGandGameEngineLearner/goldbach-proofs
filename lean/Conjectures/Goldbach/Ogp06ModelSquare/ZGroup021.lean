import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup020

-- Separated
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {Λ : Finset Sound} {a b c : Sound} {r M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ}
  {L E T H B δ : ℝ}

def alike (r : ℕ) (a b : Sound) := same r a b ∧ a.t = b.t
lemma alike.refl (r : ℕ) (a : Sound) : alike r a a := ⟨fun _ _ _ => rfl,rfl⟩
lemma alike.symm (h : alike r a b) : alike r b a := ⟨h.1.symm,h.2.symm⟩
lemma alike.trans (h : alike r a b) (k : alike r b c) : alike r a c :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

structure Family (r Q : ℕ) (T : ℝ) (Λ : Finset Sound) : Prop where
  box : ∀ a ∈ Λ, a.inBox Q T
  uniq : ∀ a ∈ Λ, ∀ b ∈ Λ, alike r a b → a = b

lemma Family.sub (h : Family r Q T Λ) {Ω : Finset Sound} (hs : Ω ⊆ Λ) : Family r Q T Ω :=
  ⟨fun a ha => h.box a (hs ha),fun a ha b hb => h.uniq a (hs ha) b (hs hb)⟩

lemma Family.insert (h : Family r Q T Λ) (ha : a.inBox Q T)
    (hn : ∀ b ∈ Λ, ¬ alike r a b) : Family r Q T (insert a Λ) := by
  constructor
  · intro c hc
    rcases mem_insert.mp hc with rfl | h1
    · exact ha
    · exact h.box _ h1
  · intro b hb c hc he
    rcases mem_insert.mp hb with rfl | h1
    · rcases mem_insert.mp hc with rfl | h2
      · rfl
      · exact (hn _ h2 he).elim
    rcases mem_insert.mp hc with rfl | h2
    · exact (hn _ h1 he.symm).elim
    exact h.uniq _ h1 _ h2 he

lemma Family.space (h : Family r Q T Λ) (ha : a ∈ Λ) (hb : b ∈ Λ)
    (hn : a ≠ b) (he : same r a b) : 4 ≤ |a.t - b.t| := by
  have hu : a.t ≠ b.t := fun h' => hn (h.uniq _ ha _ hb ⟨he,h'⟩)
  obtain ⟨i,hi⟩ := (h.box _ ha).2.2
  obtain ⟨j,hj⟩ := (h.box _ hb).2.2
  have hh : i-j ≠ 0 := sub_ne_zero.mpr (fun hg => hu (by rw [hi,hj,hg]))
  have hk : 1 ≤ |(i:ℝ)-j| := by exact_mod_cast Int.one_le_abs hh
  rw [hi,hj,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos dy_pos,
    abs_of_pos (by positivity : 0 < 2*π),le_div_iff₀ dy_pos]
  nlinarith [Real.pi_gt_three,dy_le]

def peaks (r Q R : ℕ) (T H : ℝ) (S : Finset ℕ) (g : ℕ → ℂ) :=
  ∀ Λ : Finset Sound, Family r Q T Λ → Λ.card ≤ R → ∑ a ∈ Λ, ‖read S g a‖ ≤ H

lemma peaks.select (h : peaks r Q R T H S g) (he : 0 ≤ E) (hr : H < R*E) :
    ∃ Λ : Finset Sound, Family r Q T Λ ∧ Λ.card ≤ R ∧
      ∀ a : Sound, a.inBox Q T → E < ‖read S g a‖ → ∃ b ∈ Λ, alike r a b := by
  let ok (Λ : Finset Sound) := Family r Q T Λ ∧ ∀ a ∈ Λ, E < ‖read S g a‖
  let can (n : ℕ) := ∃ Λ : Finset Sound, Λ.card = n ∧ ok Λ
  have h0 : can 0 := ⟨∅,card_empty,⟨fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩,by simp⟩
  obtain ⟨Λ,hc,hf,hs⟩ := Nat.findGreatest_spec (Nat.zero_le R) h0
  have hR : Λ.card ≤ R := hc.le.trans (Nat.findGreatest_le R)
  have hh : (Λ.card:ℝ)*E < R*E := by
    refine lt_of_le_of_lt ?_ ((h _ hf hR).trans_lt hr)
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := Λ) (f := fun _ => E) (fun a ha => (hs a ha).le)
  have hlt : Λ.card < R := Nat.cast_lt.mp (lt_of_mul_lt_mul_right hh he)
  refine ⟨Λ,hf,hR,fun a ha hu => ?_⟩
  by_contra! hn
  have hn' : a ∉ Λ := fun he => hn a he (alike.refl _ _)
  have ha' : can (Λ.card+1) := by
    refine ⟨insert a Λ,card_insert_of_notMem hn',hf.insert ha hn,?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact hu
    · exact hs _ hb
  exact Nat.findGreatest_is_greatest (by omega : Nat.findGreatest can R < Λ.card+1) hlt ha'
end Sound

end DM
end

-- Fit
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {Λ : Finset Sound} {a b c : Sound} {r M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ}
  {L E T H B δ : ℝ}

def scale (S : Finset ℕ) (g : ℕ → ℂ) (a : Sound) := read S g a / invs S
def correction (S : Finset ℕ) (g : ℕ → ℂ) (Λ : Finset Sound) (n : ℕ) :=
  ∑ a ∈ Λ, scale S g a * conj (a.val n)
def off (r Q : ℕ) (T E : ℝ) (S : Finset ℕ) : Prop :=
  ∀ a b : Sound, a.inBox Q T → b.inBox Q T → ¬ alike r a b →
    ‖read S (fun _ => 1) (a.cross b)‖ ≤ E
def sifted (r : ℕ) (S : Finset ℕ) := ∀ n ∈ S, 0 < n ∧ Rough r n

lemma scale_bound (h : peaks r Q R T (H*invs S) S g) (hp : 0 < invs S)
    (hf : Family r Q T Λ) (hr : Λ.card ≤ R) :
    ∑ a ∈ Λ, ‖scale S g a‖ ≤ H := by
  simp only [scale,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,← sum_div]
  exact (div_le_iff₀ hp).mpr (h _ hf hr)

lemma correction_bound (hc : ∑ a ∈ Λ, ‖scale S g a‖ ≤ H) (n : ℕ) :
    ‖correction S g Λ n‖ ≤ H := by
  refine (norm_sum_le ..).trans (le_trans (sum_le_sum ?_) hc)
  intro a _
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (a.bound _)

lemma read_correction (hs : sifted r S) (ha : a.q ≤ r) (hb : ∀ b ∈ Λ, b.q ≤ r)
    (g : ℕ → ℂ) :
    read S (correction S g Λ) a = ∑ b ∈ Λ, scale S g b * read S (fun _ => 1) (a.cross b) := by
  unfold read correction
  simp only [sum_mul,sum_div,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b h => sum_congr rfl fun n hn => ?_
  obtain ⟨h1,h2⟩ := hs n hn
  rw [cross_val _ _ ((h2.cop h1 a.pos ha).mul_right (h2.cop h1 b.pos (hb b h)))]
  ring

lemma fit (hs : sifted r S) (hp : 0 < invs S) (ha : a.q ≤ r) (hb : b.q ≤ r)
    (he : alike r a b) (g : ℕ → ℂ) :
    scale S g b * read S (fun _ => 1) (a.cross b) = read S g a := by
  have hv {n} (hn : n ∈ S) := he.1.eq he.2 (hs n hn).1 (hs n hn).2
  have h1 : read S g b = read S g a := by
    exact sum_congr rfl fun n hn => by rw [hv hn]
  have h2 : read S (fun _ => 1) (a.cross b) = (invs S:ℂ) := by
    rw [read,invs,Complex.ofReal_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hd,hr⟩ := hs n hn
    have hn' := hr.cop hd b.pos hb
    rw [cross_val _ _ ((hr.cop hd a.pos ha).mul_right hn'),hv hn,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,b.unit hn',one_pow,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_natCast,one_mul]
  rw [scale,h1,h2,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hp.ne')]

lemma off.control (h : off r Q T E S) (ha : a.inBox Q T) (hf : Family r Q T Λ)
    (hn : ∀ b ∈ Λ, ¬ alike r a b)
    (hc : ∑ b ∈ Λ, ‖scale S g b‖ ≤ 1) (he : 0 ≤ E) :
    ‖∑ b ∈ Λ, scale S g b * read S (fun _ => 1) (a.cross b)‖ ≤ E := by
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_of_le_one_left he hc))
  rw [sum_mul]
  exact sum_le_sum fun b hb => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h a b ha (hf.box _ hb) (hn b hb)) (norm_nonneg _)
end Sound

end DM
end

-- Residual
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {Λ : Finset Sound} {a b c : Sound} {r M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ}
  {L E T H B δ : ℝ}

lemma project (hs : sifted r S) (hp : 0 < invs S)
    (hk : peaks r Q R T (H*invs S) S g) (ho : off r Q T E S)
    (hq : Q ≤ r) (he : 0 ≤ E) (hr : H*invs S < R*E) (hh : H ≤ 1) :
    ∃ d : ℕ → ℂ, (∀ n, ‖d n‖ ≤ H) ∧
      ∀ a : Sound, a.inBox Q T → ‖read S (fun n => g n - d n) a‖ ≤ 2*E := by
  obtain ⟨Λ,hf,hR,hΛ⟩ := hk.select he hr
  have h1 := scale_bound hk hp hf hR
  have h2 := h1.trans hh
  refine ⟨correction S g Λ,correction_bound h1,?_⟩
  intro a ha
  have h3 := ha.1.trans hq
  have h4 (b) (hb : b ∈ Λ) := (hf.box _ hb).1.trans hq
  have h5 : read S (fun n => g n - correction S g Λ n) a =
      read S g a - read S (correction S g Λ) a := by
    simp only [read,sub_mul,sub_div,sum_sub_distrib]
  rw [h5,read_correction hs h3 h4 g]
  by_cases hm : ∃ b ∈ Λ, alike r a b
  · obtain ⟨b,hb,hba⟩ := hm
    have h6 : Λ.erase b ⊆ Λ := erase_subset _ _
    have h7 (c) (hc : c ∈ Λ.erase b) : ¬ alike r a c := fun hu =>
      (mem_erase.mp hc).1 (hf.uniq c (h6 hc) b hb (hu.symm.trans hba))
    have h8 := ho.control ha (hf.sub h6) h7
      ((sum_le_sum_of_subset_of_nonneg h6 (fun _ _ _ => norm_nonneg _)).trans h2) he
    rw [← sum_erase_add _ _ hb,fit hs hp h3 (h4 _ hb) hba g,
      sub_add_cancel_right,norm_neg]
    linarith
  · have hn : ∀ b ∈ Λ, ¬alike r a b := by simpa using hm
    exact (norm_sub_le _ _).trans ((add_le_add (le_of_not_gt (mt (hΛ a ha) hm))
      (ho.control ha hf hn h2 he)).trans_eq (by ring))

def roughBlock (r M : ℕ) := (block M).filter (Rough r)
lemma sifted_block (r M : ℕ) : sifted r (roughBlock r M) :=
  fun _ hn => ⟨block_pos (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩

def column (r : ℕ) (f : ℕ → ℂ) (n : ℕ) := if Rough r n then f n else 0
lemma read_column (r M : ℕ) (f : ℕ → ℂ) (a : Sound) :
    read (block M) (column r f) a = read (roughBlock r M) f a := by
  simp only [read,roughBlock,sum_filter,column,ite_mul,zero_mul,ite_div,zero_div]

theorem residual (hM : 0 < M) (hp : 0 < P) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hm : 1 ≤ δ*M)
    (hg : ∀ n ∈ roughBlock r M, ‖g n‖ ≤ B) (hb : 0 ≤ B)
    (hi : 0 < invs (roughBlock r M))
    (hk : peaks r Q R T (H*invs (roughBlock r M)) (roughBlock r M) g)
    (ho : off r Q T E (roughBlock r M))
    (hq : Q ≤ r) (he : 0 ≤ E) (hr : H*invs (roughBlock r M) < R*E) (hh : H ≤ 1) :
    ∃ d : ℕ → ℂ, (∀ n, ‖d n‖ ≤ H) ∧
      ∀ a : Sound, a.q ≤ Q → |a.t|+16+16*P ≤ T →
        ‖∑ n ∈ block M, column r (fun n => g n - d n) n * a.val n‖ / M ≤
          (B+1)*(1320*δ+80*tol P dy δ) + P*(40*(2*E)) := by
  obtain ⟨d,hd1,hd2⟩ := project (sifted_block _ _) hi hk ho hq he hr hh
  refine ⟨d,hd1,fun a ha ht => interpolate hM hp hd hd' hm (by positivity) ?_ ?_ ha ht⟩
  · intro n hn
    rw [column]
    split
    next hn' => exact (norm_sub_le _ _).trans (add_le_add (hg _ (mem_filter.mpr ⟨hn,hn'⟩))
      ((hd1 _).trans hh))
    next => rw [norm_zero];positivity
  · intro a ha
    rw [read_column];exact hd2 _ ha
end Sound

end DM
end

-- SeparateShifts
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {Λ : Finset Sound} {a b c : Sound} {r M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ}
  {L E T H B δ : ℝ}

def adjust (D : ℝ) (i : ℕ) (x : Sound × ℕ) := x.1.shift (Window.freq D i x.2)
def displacement (D : ℝ) (i : ℕ) (x : Sound × ℕ) := Window.freq D i x.2

lemma Family.separate (h : Family r Q T Λ) (hL : 1 ≤ L) (P i : ℕ) :
    sep r L (Λ ×ˢ range P) (adjust L i) (displacement L i) := by
  have hp := zero_lt_one.trans_le hL
  rintro ⟨a,j⟩ hx ⟨b,k⟩ hy hn he
  obtain ⟨ha,_⟩ := mem_product.mp hx
  obtain ⟨hb,_⟩ := mem_product.mp hy
  change same r a b at he
  change 1 ≤ |L*((a.t+Window.freq L i j) - (b.t+Window.freq L i k))| ∨
    1 ≤ |Window.freq L i j - Window.freq L i k|
  rw [show (a.t+Window.freq L i j)-(b.t+Window.freq L i k)=
    a.t-b.t+(Window.freq L i j-Window.freq L i k) by ring]
  by_cases h1 : a = b
  · subst b
    have hk : (k:ℤ)-j ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show k ≠ j from fun h2 => hn (by rw [h2])))
    have h2 : (1:ℝ) ≤ |(k:ℝ)-j| := by exact_mod_cast Int.one_le_abs hk
    left
    rw [sub_self,zero_add,show L*(Window.freq L i j-Window.freq L i k) =
      2*π*((k:ℝ)-j) by unfold Window.freq;field_simp;ring,abs_mul,
      abs_of_pos (by positivity : 0 < 2*π)]
    nlinarith [Real.pi_gt_three]
  apply or_iff_not_imp_right.mpr
  intro hu
  rw [abs_mul,abs_of_pos hp]
  apply one_le_mul_of_one_le_of_one_le hL
  have ht := h.space ha hb h1 he
  have h2 := abs_sub_abs_le_abs_sub (a.t-b.t) (-(Window.freq L i j-Window.freq L i k))
  rw [sub_neg_eq_add,abs_neg] at h2
  linarith

lemma Family.shift_bound (h : Family r Q T Λ) (hL : 1 ≤ L)
    {i : ℕ} (hi : i ∈ range P) (hq : Q ≤ r) {Y : ℝ} (ht : T+16*P ≤ 32*Y)
    (x) (hx : x ∈ Λ ×ˢ range P) : (adjust L i x).rangeOK Y r := by
  obtain ⟨ha,hj⟩ := mem_product.mp hx
  have h1 := h.box _ ha
  exact ⟨h1.1.trans hq,(abs_add_le ..).trans ((add_le_add h1.2.1
    (freq_bound (by linarith) hi hj)).trans ht)⟩
end Sound

end DM
end

-- Wide
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {Λ : Finset Sound} {a : Sound} {r M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ}
  {L E T H B δ Y z y u v : ℝ} {F : ℕ → ℝ}

def grant (R : ℕ) (L z y : ℝ) :=
  16*invs (band z y)/Real.log z * (1 + 16*L*(Bins.budget R)^2)

def dualPrice (R : ℕ) (L z y B : ℝ) := 3/L*B * grant R L z y

lemma Room.shifts (h : Room Y L z y r R) (hz : 1 < z)
    (hs : Family r Q T Λ) (hR : Λ.card*P ≤ R) (hq : Q ≤ r)
    (ht : T+16*P ≤ 32*Y) (hf : ∀ p ∈ band z y, |F p| ≤ 4) {i : ℕ} (hi : i ∈ range P) :
    ∑ a ∈ Λ, ∑ j ∈ range P, cost (Window.freq L i j) *
      ‖poly (band z y) F (a.shift (Window.freq L i j))‖^2 ≤ grant R L z y := by
  have he := h.bessel hz (hs.separate h.scale P i)
    (by rwa [card_product,card_range]) (hs.shift_bound h.scale hi hq ht) F hf
  rw [sum_product] at he
  exact he

lemma Room.row (h : Room Y L z y r R) (hz : 1 < z)
    (hs : Family r Q T Λ) (hR : Λ.card*P ≤ R) (hq : Q ≤ r)
    (ht : T+16*P ≤ 32*Y) (hf : ∀ p ∈ band z y, |F p| ≤ 4) {i : ℕ} (hi : i ∈ range P)
    (hu : u ≤ v) (hv : v-u ≤ 1) (hb : 0 ≤ B)
    (hk : ∀ a ∈ Λ, ∀ t : ℝ, |t| ≤ 16*P →
      ‖read S g (a.shift t)‖ ≤ ‖poly (band z y) F (a.shift t)‖^2 * B) :
    ∑ a ∈ Λ, ∑ j ∈ range P, ‖coeff L u v (fun _ => 1) (Window.freq L i j)‖ *
      ‖read S g (a.shift (Window.freq L i j))‖ ≤ dualPrice R L z y B := by
  have hl := zero_lt_one.trans_le h.scale
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.shifts hz hs hR hq ht hf hi)
    (by positivity : 0 ≤ 3/L*B))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  exact (mul_le_mul (coeff_short hl hu hv _) (hk a ha _ (freq_bound
    (by linarith [h.scale]) hi hj)) (norm_nonneg _) (mul_nonneg (by positivity)
    (cost_pos _).le)).trans_eq (by ring)

lemma Room.wide (h : Room Y L z y r R) (hz : 1 < z)
    (hs : Family r Q T Λ) (hR : Λ.card*P ≤ R) (hq : Q ≤ r)
    (ht : T+16*P ≤ 32*Y) (hf : ∀ p ∈ band z y, |F p| ≤ 4) (hp : 0 < P)
    (hu : u ≤ v) (hv : v-u ≤ 1) (hb : 0 ≤ B)
    (hk : ∀ a ∈ Λ, ∀ t : ℝ, |t| ≤ 16*P →
      ‖read S g (a.shift t)‖ ≤ ‖poly (band z y) F (a.shift t)‖^2 * B) :
    ∑ a ∈ Λ, ‖scan S g a 0 (approx P L u v (fun _ => 1))‖ ≤ dualPrice R L z y B := by
  refine (sum_le_sum (fun a (_ : a ∈ Λ) => scan_norm hp g S a continuous_const 0 L u v)).trans ?_
  rw [← sum_div,sum_comm]
  refine (div_le_div_of_nonneg_right (sum_le_card_nsmul _ _ _
    (fun _ hi => h.row hz hs hR hq ht hf hi hu hv hb hk)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [nsmul_eq_mul,card_range,mul_div_cancel_left₀ _ (by positivity)]
end Sound

end DM
end

-- WindowCost
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {Λ : Finset Sound} {a : Sound} {r M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ}
  {L E T H B δ Y z y u v : ℝ} {F : ℕ → ℝ}

def mask (M : ℕ) (n : ℕ) (P : ℕ) (L : ℝ) :=
  |hard (Real.log M) (Real.log (2*(M:ℝ))) (Real.log n) -
    Window.cut P L (Real.log M) (Real.log (2*(M:ℝ))) (Real.log n)|

def smoothCost (P : ℕ) (L δ E J H : ℝ) := E*H + (2*tol P L δ*J+16*δ)/E

lemma mask_le (hL : 1 ≤ L) (hp : 0 < P) (hM : 0 < M) (n : ℕ) :
    mask M n P L ≤ 1 := by
  apply global hp (zero_lt_one.trans_le hL) (Real.log_le_log (by positivity) (by linarith))
  rw [Real.log_mul (by norm_num) (by positivity : (M:ℝ) ≠ 0)]
  linarith [show Real.log 2 ≤ 1 from dy_le]

lemma mask_total (hL : 1 ≤ L) (hp : 0 < P) (hM : 0 < M) (hm : Real.log (2*(M:ℝ)) ≤ L/2)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hdm : 1 ≤ δ*M) (hs : ∀ n ∈ S, 0 < n)
    (hs' : ∀ n ∈ S, Real.log n ≤ L/2) (hj : invs S ≤ B) :
    ∑ n ∈ S, mask M n P L / n ≤ 2*tol P L δ*B+16*δ := by
  have h1 : 0 < (M:ℝ) := by exact_mod_cast hM
  have h (n : ℕ) (hn : n ∈ S) := div_le_div_of_nonneg_right
    (char_err hp (zero_lt_one.trans_le hL) hd (by linarith)
      (by exact_mod_cast hM : (1:ℝ) ≤ M) hm (hs' n hn)) (Nat.cast_nonneg (α := ℝ) n)
  refine (sum_le_sum h).trans ?_
  simp only [add_div,sum_add_distrib]
  refine add_le_add ?_ (fringe_sum h1 hd' hdm hs)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) (tol_nn P L δ)))
  rw [invs,mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

def sqsum (S : Finset ℕ) (g : ℕ → ℂ) := ∑ n ∈ S, ‖g n‖^2/n

lemma mask_pay (e x m : ℝ) (he : 0 < e) (hx : 0 ≤ x) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    x*m ≤ e*x^2 + m/e := by
  by_cases h : x ≤ 1/e
  · exact (mul_le_mul_of_nonneg_right h hm).trans
      (le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring)))
  have hx' := ((div_lt_iff₀ he).mp (lt_of_not_ge h)).le
  nlinarith [mul_le_of_le_one_right hx hm',mul_le_mul_of_nonneg_left hx' hx,
    div_nonneg hm he.le]

lemma mask_sum (hL : 1 ≤ L) (hp : 0 < P) (hM : 0 < M) (hm : Real.log (2*(M:ℝ)) ≤ L/2)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hdm : 1 ≤ δ*M) (hs : ∀ n ∈ S, 0 < n)
    (hs' : ∀ n ∈ S, Real.log n ≤ L/2) (hj : invs S ≤ B) (he : 0 < E)
    (hg : sqsum S g ≤ H) :
    ∑ n ∈ S, ‖g n‖*mask M n P L / n ≤ smoothCost P L δ E B H := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hg he.le)
    (div_le_div_of_nonneg_right (mask_total hL hp hM hm hd hd' hdm hs hs' hj) he.le))
  rw [sqsum,mul_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  exact (div_le_div_of_nonneg_right (mask_pay E _ _ he (norm_nonneg (g n))
    (show 0 ≤ mask M n P L from abs_nonneg _) (mask_le hL hp hM n))
    (Nat.cast_nonneg (α:=ℝ) n)).trans_eq (by ring)
end Sound

end DM
end

-- WindowTransfer
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {Λ : Finset Sound} {a : Sound} {r M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ}
  {L E T H B δ Y z y u v : ℝ} {F : ℕ → ℝ}

def smooth (P M : ℕ) (L : ℝ) :=
  approx P L (Real.log M) (Real.log (2*(M:ℝ))) (fun _ => 1)

def space (P M : ℕ) (L B H : ℝ) (S : Finset ℕ) (f : ℕ → ℂ) :=
  block M ⊆ S ∧ (∀ n ∈ S, 0 < n) ∧ (∀ n ∈ S, Real.log n ≤ L/2) ∧
  invs S ≤ B ∧ ∃ δ E : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 ≤ δ*M ∧ 0 < E ∧
    smoothCost P L δ E B (sqsum S f) ≤ H

lemma block_hard (hM : 0 < M) {n : ℕ} (hn : 0 < n) :
    hard (Real.log M) (Real.log (2*(M:ℝ))) (Real.log n) =
    if n ∈ block M then 1 else 0 := by
  rw [log_interval (by positivity : 0 < (M:ℝ)) (by positivity : 0 < (n:ℝ))]
  have he : ((M:ℝ) < n ∧ (n:ℝ) ≤ 2*M) ↔ n ∈ block M := by
    rw [block,mem_Ioc];norm_cast
  simp only [he]

lemma sharp_eq (hM : 0 < M) (ha : block M ⊆ S) (hs : ∀ n ∈ S, 0 < n)
    (g : ℕ → ℂ) (a : Sound) :
    read (block M) g a = scan S g a 0
      (fun x => (hard (Real.log M) (Real.log (2*(M:ℝ))) x:ℂ)) := by
  have hh : (S.filter fun n => n ∈ block M) = block M := by ext n; simp only [mem_filter,and_iff_right_iff_imp];exact fun h => ha h
  rw [read,scan,← hh]
  rw [sum_filter]
  refine sum_congr rfl fun n hn => ?_
  rw [sub_zero,block_hard hM (hs _ hn)]
  split <;> simp

lemma space.le (h : space P M L B H S g) (hL : 1 ≤ L)
    (hp : 0 < P) (hM : 0 < M) (a : Sound) :
    ‖read (block M) g a‖ ≤ ‖scan S g a 0 (smooth P M L)‖+H := by
  obtain ⟨ha,hs,hs',hj,δ,E,hd,hd',hdm,he,hk⟩ := h
  have hm : Real.log (2*(M:ℝ)) ≤ L/2 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      hs' (2*M) (ha (mem_Ioc.mpr ⟨by omega,le_rfl⟩))
  refine le_trans (norm_le_norm_sub_add _ (scan S g a 0 (smooth P M L))) ?_
  rw [add_comm _ H]
  refine add_le_add_left (le_trans ?_ ((mask_sum (g:=g) hL hp hM hm hd hd' hdm hs hs' hj he le_rfl).trans hk)) _
  rw [sharp_eq hM ha hs,scan,scan,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun n hn => ?_)
  rw [← mul_sub,norm_mul,norm_div,norm_mul,Complex.norm_natCast,sub_zero,smooth,← cut_eq,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (a.bound _)) (abs_nonneg _)) (Nat.cast_nonneg _)
end Sound

end DM
end

-- WideBound
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {Λ : Finset Sound} {a : Sound} {r M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ}
  {L E T H B δ Y z y u v : ℝ} {F : ℕ → ℝ}

lemma Room.aggregate (h : Room Y L z y r R) (hz : 1 < z)
    (hs : Family r Q T Λ) (hR : Λ.card*P ≤ R) (hq : Q ≤ r)
    (ht : T+16*P ≤ 32*Y) (hf : ∀ p ∈ band z y, |F p| ≤ 4) (hp : 0 < P)
    (hM : 0 < M) (hb : 0 ≤ B) (hg : space P M L E H S g)
    (hk : ∀ a ∈ Λ, ∀ t : ℝ, |t| ≤ 16*P →
      ‖read S g (a.shift t)‖ ≤ ‖poly (band z y) F (a.shift t)‖^2 * B) :
    ∑ a ∈ Λ, ‖read (block M) g a‖ ≤ dualPrice R L z y B + Λ.card*H := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hl : Real.log (2*(M:ℝ))-Real.log M = dy := by
    rw [Real.log_mul (by norm_num) hm.ne',add_sub_cancel_right,dy]
  refine (sum_le_sum (fun a _ => hg.le h.scale hp hM a)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add_left (h.wide hz hs hR hq ht hf hp
    (Real.log_le_log hm (by linarith : (M:ℝ) ≤ 2*M)) (hl.le.trans dy_le) hb hk) _

structure Factor (P M : ℕ) (L E H z y B : ℝ) (S : Finset ℕ) (g : ℕ → ℂ) (F : ℕ → ℝ)
    (f : Sound → Prop) : Prop where
  sp : space P M L E H S g
  bound : ∀ a : Sound, f a → ∀ t : ℝ, |t| ≤ 16*P →
    ‖read S g (a.shift t)‖ ≤ ‖poly (band z y) F (a.shift t)‖^2 * B

lemma Factor.bound_sum {f : Sound → Prop} {g' : ℕ → ℂ}
    (h : Factor P M L E H z y B S g F f)
    (hr : Room Y L z y r R) (hz : 1 < z) (hs : Family r Q T Λ)
    (hR : Λ.card*P ≤ R) (hq : Q ≤ r)
    (ht : T+16*P ≤ 32*Y) (hf : ∀ p ∈ band z y, |F p| ≤ 4) (hp : 0 < P)
    (hM : 0 < M) (hb : 0 ≤ B) (hΛ : ∀ a ∈ Λ, f a)
    (hg : ∀ a ∈ Λ, ‖read (roughBlock r M) g' a‖ ≤ ‖read (block M) g a‖ + H) :
    ∑ a ∈ Λ, ‖read (roughBlock r M) g' a‖ ≤ dualPrice R L z y B + Λ.card*(H+H) := by
  have h1 := hr.aggregate hz hs hR hq ht hf hp hM hb h.sp
    (fun a ha => h.bound a (hΛ _ ha))
  refine (sum_le_sum hg).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact (add_le_add_left h1 _).trans_eq (by ring)
end Sound

end DM
end
