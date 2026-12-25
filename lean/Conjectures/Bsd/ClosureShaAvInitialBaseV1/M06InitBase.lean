import Conjectures.Bsd.ClosureShaAvInitialBaseV1.M05InitBase

/-!
ClosureShaAvInitialBaseV1 part 6/7 (8 spec modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialBaseV1

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.Price.Power ===
section
/-!
# Taking roots of price upper bounds

If a block (tensor power) is a sum of terms with price bounds, the
`ShortSupply` witnesses for those terms combine over repetitions of the
block. In the log-cardinality rate we need only pay an additional
`bits`(index set) per block. In particular we have a price upper bound
if blocks give arbitrarily good rates with o(block length) additional
bits.

The bookkeeping uses `Rate`: supplies along affine lines with arbitrary
fixed overhead in cost and log-cardinality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}

namespace ShortSupply

theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]

theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]

theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)

theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))

end ShortSupply

def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)

theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩

/-- Supply along any slope pair on a finite initial segment. -/
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)

theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)

theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)

theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl

/-- Pool equal letters of a word together for supply estimates. -/
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))

theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)

/-- An upper bound from arbitrarily good growing blocks. -/
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.Price.Power ===

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.Flat.Defs ===
section
/-!
# Ordinary flat prices for arithmetic transfer in EP

These definitions are for Paper 3 ('EP', e and π) transfer results,
also Paper 4's specialized transfer. For ordinary flat prices we use
`SensorTwo.FlatTest` (also applicable in Paper 1). As we'll detail
separately, these are exactly ordinary flat prices: the direct sum convention
with common formats is harmless by zero-padding; the rules force all normalizations.
`FTP` is an upper bound on price, i.e., the supremum of log prices.
We use it at nonempty finite layouts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p

/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0

/-- One shared label, nonempty finite support, size ≥ 2 as in EP. -/
structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size

namespace Label

variable (l : Label)

instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩

abbrev Index := ↥l.S → Fin l.size

def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _

def tensor : l.Index → ℤ :=
  shared _ _ _

def cost : ℝ :=
  width l.S * Real.logb 2 l.size

end Label

/-- Product of finitely many shared labels (possibly overlapping).
E.g., use `t.Y` for the entries; `t.cost` for price (justified separately).
Open `Classical` for `Fintype t.Index` as needed. -/
structure Target where
  n : ℕ
  label : Fin n → Label

namespace Target

variable (t : Target)

abbrev Index := ∀ i, (t.label i).Index

def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout

def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor

def cost : ℝ := ∑ i, (t.label i).cost

def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)

end Target

lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact ite_eq_left ‹_›
  · exact (hi rfl).elim

lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.Flat.Defs ===

-- === BEGIN OAI.NumberTheory.RankCircuits.WCompiler ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open scoped Pointwise
open Set

variable {S : Scene} {p : Nat.Primes} {α β : Type}

lemma PosBand.smul {F : Frame S} {U : Set F.M} (h : PosBand U) {t : ℝ}
    (ht : 0 < t) : PosBand (t • U) := by
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨t*a,t*b,mul_pos ht ha, ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨mul_lt_mul_of_pos_left (hb hq).1 ht,
    mul_lt_mul_of_pos_left (hb hq).2 ht⟩

lemma PosBand.window {F : Frame S} {U : Set F.M} (h : PosBand U) (hu : IsCell U) :
    F.Window U := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨hu, ⟨a, max (a+1) b, ha,
    lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩,
    fun _ hx => ⟨(hb hx).1,lt_of_lt_of_le (hb hx).2 (le_max_right _ _)⟩⟩


namespace WLabel

variable (p : Nat.Primes)

private def con (c : Cp p) : Word S (Cp p) α := .leaf fun _ => c

private def power (w : Word S (Cp p) α) : ℕ → Word S (Cp p) α
  | 0 => con p 1
  | n+1 => .mul (power w n) w

private lemma eval_con (X : World S p α) (c) :
    X.x.eval (con p c) = algebraMap (Cp p) X.M.A c :=
  X.x.val.commutes c

private lemma eval_power (X : World S p α) (w) (n : ℕ) :
    X.x.eval (power p w n) = X.x.eval w ^ n := by
  induction n <;> simp_all [power,pow_succ,Model.Symbol.eval, eval_con]

def sensorWord (F : Frame S) (U : Set F.M) (h : IsCell U) :
    ℕ → ℤ → Word S (Cp p) (Ainf p)
  | 0, j => .cut F (((p.val : ℝ)^j) • U)
      (h.smul (Model.scale_pos p j)) (.leaf (W.ghost j))
  | n+1, j => .mul (con p (p.val : Cp p)⁻¹)
      (.add (sensorWord F U h n j)
        (.mul (con p (-1)) (power p (sensorWord F U h n (j + -1)) p.val)))

lemma eval_word (X : World S p (Ainf p)) (F : Frame S) (U : Set F.M) (h : IsCell U)
    (n : ℕ) (j : ℤ) :
    X.x.eval (sensorWord p F U h n j) =
      W.ghost j (W.D^[n] (X.proj F U id)) := by
  induction n generalizing j with
  | zero =>
    simp [sensorWord,Model.Symbol.eval,World.proj, X.M.ghost_e F h, X.x.ghost_wval]

  | succ n ih =>
    simp [sensorWord,Model.Symbol.eval,eval_con,eval_power,ih,Function.iterate_succ_apply']
    rw [W.ghost_eq _ (W.D _),W.seq_D,W.ghost_eq,W.ghost_eq]
    simp [W.delta, W.shift,Algebra.smul_def,sub_eq_add_neg]

variable (l : WLabel S)

/-- Eligibility: the range where the compiled test implements the W test. -/
def Ready (j : ℤ) (h d : ℝ) :=
  ∀ q ∈ l.U, (p.val : ℝ)^j * (h + q.fst * d) ≤ Real.log p.val

variable {p}

/-- One of the compiled operand tests. -/
def test (f : α → Ainf p) (j : ℤ) (c h d : ℝ) (n : ℕ) :
    ATest S (Cp p) α where
  F := l.F
  U := ((p.val : ℝ)^j) • l.U
  window := (l.pos.smul (Model.scale_pos p j)).window (l.cell.smul (Model.scale_pos p j))
  center := c
  word := (sensorWord p l.F l.U l.cell n j).map f
  h := (p.val : ℝ)^j * h
  d := d

def compile (f : α → Ainf p) (j : ℤ) (c h d : ℝ) : Multiset (ATest S (Cp p) α) :=
  (Multiset.range l.k).map (l.test f j c h d)


variable (f : α → Ainf p) (j : ℤ) (c h d : ℝ)

lemma mem_compile (t) : t ∈ l.compile f j c h d ↔ ∃ n < l.k, t = l.test f j c h d n := by
  simp [compile,eq_comm]

lemma compile_pull (x : β → α) :
    (l.compile f j c h d).map (ATest.pull x) = l.compile (f ∘ x) j c h d := by
  unfold compile
  rw [Multiset.map_map]
  congr 1
  ext n
  simp [ATest.pull,test,Word.map_map]

lemma compile_shift (a : ℝ) :
    (l.compile f j c h d).map (ATest.shift a) = l.compile f j (c+a) h d := by
  unfold compile
  rw [Multiset.map_map]
  rfl

lemma compile_held {K : Type} [Field K] (C : Config S K α)
    (hf : C.Holds (S.core c) f) :
    ∀ t ∈ l.compile f j c h d, t.Held C := by
  intro t ht
  obtain ⟨n,_,rfl⟩ := (mem_compile ..).mp ht
  simp only [test,ATest.Held,Word.all_map]
  exact Word.all_of_forall (fun g _ _ h => congrArg g (hf h)) _

lemma compile_mix (t h₀ h₁ d₀ d₁ : ℝ) :
    ATest.Mix t (l.compile f j c h₀ d₀) (l.compile f j c h₁ d₁)
      (l.compile f j c ((1-t)*h₀+t*h₁) ((1-t)*d₀+t*d₁)) := by
  unfold compile
  generalize Multiset.range l.k = ns
  induction ns using Multiset.induction_on with
  | empty => simpa using ATest.Mix.refl _

  | @cons n ns ih =>
    simp only [Multiset.map_add, Multiset.map_singleton, ← Multiset.singleton_add]
    refine ATest.Mix.add ?_ ih
    unfold test
    rw [show (p.val : ℝ)^j * ((1-t)*h₀+t*h₁) =
      (1-t)*((p.val : ℝ)^j*h₀)+t*((p.val : ℝ)^j*h₁) by ring]
    exact .test

open Filter Topology

lemma eventually_ready (p : Nat.Primes) (l : WLabel S) (h d : ℝ) :
    ∀ᶠ j in atBot, l.Ready p j h d := by
  obtain ⟨a,b,_,hb⟩ := l.pos
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have g : Tendsto (fun j : ℤ => (p.val : ℝ)^j) atBot (𝓝 0) := by
    simp_rw [← Real.rpow_intCast]
    exact (tendsto_rpow_atBot_of_base_gt_one _ hp).comp (tendsto_intCast_atBot_iff.mpr tendsto_id)
  have e (x : ℝ) : ∀ᶠ j : ℤ in atBot, (p.val : ℝ)^j * (h + x*d) ≤ Real.log p.val :=
    (g.mul_const (h+x*d)).eventually (ge_mem_nhds (by simpa using Real.log_pos hp))
  filter_upwards [e a,e b] with j ja jb
  intro q hq
  rcases le_total d 0 with hd|hd
  · apply le_trans _ ja
    gcongr 2
    exact mul_le_mul_of_nonpos_right (hb hq).1.le hd
  · apply le_trans _ jb
    gcongr
    exact (hb hq).2.le


end WLabel

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
-- === END OAI.NumberTheory.RankCircuits.WCompiler ===

-- === BEGIN OAI.NumberTheory.RankCircuits.WTag ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Module
open scoped Pointwise
open scoped NumberField TensorProduct

variable {S : Scene} {p : Nat.Primes} {K α ι : Type} [Field K]

namespace W

variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

/-- Evaluation by a given color and ghost. -/
def branchEval (v : FinEmb K p) (j : ℤ) :
    Over K (W p A) →+* A :=
  Over.lift (ghost j)
    ((algebraMap (Cp p) A).comp (v.comp (algebraMap (𝓞 K) K)))

@[simp] lemma branchEval_tmul (v : FinEmb K p) (j : ℤ) (x : W p A) (y : 𝓞 K) :
    branchEval v j (x ⊗ₜ y) =
      ghost j x * algebraMap (Cp p) A (v (y : K)) := by
  simp [branchEval]

/-- Branch ideal. -/
def branch (v : FinEmb K p) (j : ℤ) : Ideal (Over K (W p A)) :=
  RingHom.ker (branchEval v j)

lemma mem_branch (v : FinEmb K p) (j : ℤ) (x : Over K (W p A)) :
    x ∈ branch v j ↔ branchEval v j x = 0 := Iff.rfl

end W


namespace Spectrum

namespace Model

variable (M : Model S (Cp p))

def oe (F : Frame S) (U : Set F.M) :
    Over K (W p M.A) →+ Over K (W p M.A) :=
  Over.lmap (M.wact.e F U).toAddMonoidHom

lemma coord_oe (b : Basis ι ℤ (𝓞 K)) (i : ι) (F : Frame S) (U : Set F.M)
    (x : Over K (W p M.A)) :
    Over.coord b i (M.oe F U x) = M.wact.e F U (Over.coord b i x) := by simp [oe]

lemma branchEval_oe (v : FinEmb K p) (F : Frame S) {U : Set F.M}
    (h : IsCell U) (x : Over K (W p M.A)) :
    W.branchEval v 0 (M.oe F U x) = M.act.e F U (W.branchEval v 0 x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp_all
  | tmul x y =>
    simp only [oe, Over.lmap_tmul, LinearMap.toAddMonoidHom_coe, W.branchEval_tmul,
      ghost_e M F h]
    rw [zpow_zero, one_smul,mul_comm (W.ghost 0 x), mul_comm _ (algebraMap _ _ _),
      ← Algebra.smul_def,← Algebra.smul_def,map_smul]
  | add _ _ _ _ => simp_all

end Model


namespace World

variable [NumberField K] (w : World S p α)

def overVal : (α → Over K (Ainf p)) →+* Over K (W p w.M.A) :=
  (Over.map w.x.wval.toRingHom).comp (Over.pi _ _ _).symm.toRingHom

lemma coord_overVal (b : Basis ι ℤ (𝓞 K)) (i : ι) (f : α → Over K (Ainf p)) :
    Over.coord b i (w.overVal f) = w.x.wval (fun a => Over.coord b i (f a)) := by
  simp [overVal]

lemma branchEval_overVal (v : FinEmb K p) (j : ℤ) (f : α → Over K (Ainf p)) :
    W.branchEval v j (w.overVal f) = w.x.val (fun a => W.branchEval v j (f a)) := by
  obtain ⟨z,rfl⟩ := (Over.pi _ _ _).surjective f
  simp [overVal,Over.pi_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp; exact (map_zero _).symm
  | add _ _ hx hy =>
    simp [hx,hy]
    rw [← map_add]
    rfl
  | tmul x y =>
    simp [Model.Symbol.ghost_wval]

    rw [← w.x.val.commutes,← map_mul]
    rfl

def signal : (α → 𝓞 K) →+* Over K (W p w.M.A) :=
  w.overVal.comp (RingHom.pi fun a => (Over.ofR _).comp (Pi.evalRingHom _ a))

lemma coord_signal (b : Basis ι ℤ (𝓞 K)) (i : ι) (f : α → 𝓞 K) :
    Over.coord b i (w.signal f) = w.x.wval (fun a => (b.repr (f a) i : Ainf p)) := by
  simp [signal,coord_overVal]

lemma branchEval_signal (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) :
    W.branchEval v j (w.signal f) = w.x.val (fun a => v (f a)) := by
  simp [signal,branchEval_overVal,Over.ofR_apply]

/-- Tag of order n on a particular cell. Demand on subcells/bands where indicated. -/
def Tag (F : Frame S) (U : Set F.M) (v : FinEmb K p) (n : ℕ)
    (f : α → 𝓞 K) : Prop :=
  w.M.oe F U (w.signal f) ∈ (W.branch v 0) ^ n

lemma tag_one (F : Frame S) {U : Set F.M} (h : IsCell U) (v : FinEmb K p) (f : α → 𝓞 K) :
    w.Tag F U v 1 f ↔ w.M.act.e F U (w.x.val (fun a => v (f a))) = 0 := by
  rw [Tag,pow_one (W.branch (A := w.M.A) v 0),W.mem_branch, w.M.branchEval_oe v F h,branchEval_signal]

end World

end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
end
-- === END OAI.NumberTheory.RankCircuits.WTag ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Target ===
section
/-!
# From zeros to prime excess

Statement interface. For the proof see `Primes.Theorem`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter

/-- Prime excess lemma needed for the main argument (cf. Lemma a:target).

Here we select the top field; `q` can be any prime;
split/principal hypotheses are not needed until we do arithmetic with digits, and
primes for that purpose are supplied separately (see `HasDigitPrimes`).
Frequency in `Scale.large` means arbitrarily large scale with fixed parameters including `q`;
see `Primes.Scale` for our exponents, regularity, and asymptotic conventions.
`Chebotarev` is the qualitative input also needed for the same field in the boost step. -/
def PrimeTarget : Prop :=
  ¬ CriticalLine →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Chebotarev K ∧
        ∀ q : ℕ, q.Prime → ∃ (h : Gal(K/ℚ)) (P : ScaleParams),
          ∃ᶠ s in Scale.large q P, s.Excess h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Target ===

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.Price.Sums ===
section
/-!
# Adding price bounds

Expand a block power of a sum and group the words by type. Within one type
the terms are restrictions of a common resource (in fact permutations), so
we can use `TP.sum_res`. This charges width times the log of the type class
size. There are just subexponentially many types, so the block criterion lets
us combine without further loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩

theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩

open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h

open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn

/-- Kraft length of a word is at least log size of its type class. -/
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha

variable {S X : Type} [Dist S] {L : Layout S X}

omit [Dist S] in
/-- Products of the same type are mutual restrictions by local permutation. -/
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha

variable [Finite X] {w p q : ℝ}

/-- Assign each summand a length. Pay width times length. -/
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm

/-- Uniform sum bound. -/
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)

/-- Sharp sum bound, in exponential form. -/
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)

theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)

theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])

theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)

theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw

end OAI.NumberTheory.Transcendence.Tensor
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.Price.Sums ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs ===
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/-- Logarithm in `WithBot ℝ`, bot if input zero. Used for nonnegative
arguments. -/
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

/-- Inverse operation, 0 at bot. -/
def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

/-- Strict scaling, sending bot to bot regardless of the factor. -/
def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)

/-- LogSumExp in `WithBot ℝ` at nonnegative width `w`. -/
def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))

/-- Disjoint support at **each** of the sites `s`. -/
def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

/-- Price without a direct sum law. Local operations are monotone
non-increasing if operator norm (max entry) ≤ 1; using arbitrary
pure kernels as in `Layout.Res` to encompass changes of format
and simultaneous operations. -/
structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T

/-- Price on an arbitrary site type. -/
structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))

/-- Real value, default zero for the zero tensor. -/
def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

/-- Price on the plane. -/
abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v

/-- Trivial absolute value of a field. -/
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial

/-- Cold plane price, homogeneous in position. -/
structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs ===

-- === BEGIN OAI.NumberTheory.RankCircuits.WAPI ===
section
/-!
# W seam specifications

Temporary hypotheses for pressure desks. To be proved.
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open scoped NumberField

variable {S : Scene} {p : Nat.Primes} {α β : Type}

/-- Explicit form of one compiled test's target. -/
def WLabel.Accepts (l : WLabel S) (N : Word S (Cp p) α → ℝ)
    (f : α → Ainf p) (j : ℤ) (h d : ℝ) (n : ℕ) : Prop :=
  let t := l.test f j 0 h d n
  Meets N t.word t.F t.U (fun r => t.h + t.d*r)

/-- Label for a single p-shell. -/
def WLabel.shell (p : Nat.Primes) (F : Frame S) (a : ℝ) (ha : 0 < a) (k : ℕ) : WLabel S where
  F := F
  U := strip a (p.val * a)
  cell := F.slab_cell ⟨a, _, ha, by
    simpa using mul_lt_mul_of_pos_right (show 1 < (p.val : ℝ) by
      exact_mod_cast p.property.one_lt) ha⟩
  pos := ⟨a,p.val*a,ha,Subset.rfl⟩
  k := k

namespace World


/-- transport to center+e, possibly also extending -/
def Shift (w w' : World S p α) (e : ℝ) : Prop :=
  ∀ (F : Frame S) (U : Set F.M) (h : IsCell U), HBd U → ∀ b,
    (∀ q ∈ U, e*q.fst ≤ b) → ∀ v : Word S (Cp p) α,
      w'.N (v.cut F U h) ≤ Real.exp b * w.N (v.cut F U h)

lemma proj_eq_zero_iff (w : World S p α) (F : Frame S) {U : Set F.M}
    (h : IsCell U) (f : α → Ainf p) :
    w.proj F U f = 0 ↔ ∀ j : ℤ,
      w.N ((Word.leaf (fun a => W.ghost j (f a))).cut F _
        (h.smul (Model.scale_pos p j))) = 0 := by
  simp only [N,Model.Symbol.eval,norm_eq_zero]
  have g (j) : W.ghost j (w.proj F U f) = _ := Eq.trans
    (w.M.ghost_e F h _ j) (congrArg _ (w.x.ghost_wval f j))
  simp only [← g]
  constructor
  · intro e j; rw [e,map_zero]
  · intro e; exact W.ext fun j => by rw [e,map_zero]

lemma hit_map (w : World S p α) (f : α → β) (l : WLabel S) (h d) (g) :
    (w.map f).Hit l h d g ↔ w.Hit l h d (g ∘ f) := by
  change w.M.Clears _ _ _ _ _ ((w.x.map f).wval g) ↔ _
  rw [Model.Symbol.wval_map]
  rfl


/-- main scalar spectral placeholders -/
class Rules (S : Scene) (p : Nat.Primes) : Prop where
  accepts {α : Type} (w : World S p α) (l : WLabel S) (j : ℤ) (h d) (hj : l.Ready p j h d) (f) :
    w.Hit l h d f ↔ ∀ n < l.k, l.Accepts w.N f j h d n

  hit_mono {α : Type} {w : World S p α} {l : WLabel S} {h d h' d' : ℝ} {k : ℕ} {f} :
    w.Hit l h d f → k ≤ l.k →
    (∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) → w.Hit {l with k} h' d' f

  hit_free {α : Type} (w : World S p α) (l : WLabel S) (h d) (f) :
    (∀ q ∈ l.U, h + q.fst*d ≤ 0) → w.Hit l h d f

  shift_hit {α : Type} {w w' : World S p α} {e} {l : WLabel S} {h d f} :
    w.Shift w' e → w.Hit l h d f → w'.Hit l h (d - e) f

  shift_carries {α : Type} {w w' : World S p α} {e} :
    w.Shift w' e → w.Carries id w' id

  carries_closed {α β X : Type} {f : α → X} {g : β → X}
      {w : World S p α} {w' : World S p β} :
    w'.N ∈ closure (World.N '' {u | w.Carries f u g}) → w.Carries f w' g


  /-- Information sampled in the first k digits of an integer signal.
  This form interfaces to Arena.copy_bit. -/
  digit {α : Type} {w : World S p α} : w.Forward →
    ∀ (x : α → ℤ) {a} (ha : 0 < a) (k : ℕ) (F : Frame S) {d}, 0 ≤ d →
    w.Hit (.shell p F a ha k) 0 d (fun j => x j) →
    ∀ (z : α → Bool), (∀ i j, x i ≡ x j [ZMOD ((p.val : ℤ)^k)] → z i = z j) →
    ∀ b : Band,
      w.N ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab b)
        (F.slab_cell b)) ≤ Real.exp (-(d*b.a))

  /-- Small-distance digit probe free from quietthrough. -/
  quiet_hit {α : Type} {w : World S p α} (f) (l : WLabel S) :
    w.QuietThrough f l.k → ∃ d > 0, w.Hit l 0 d f

  /-- Quiet observed through joint residues of tuple. -/
  quiet_residue {α ι X : Type} [Finite α] {w : World S p α} :
    w.Forward → ∀ (x : ι → α → ℤ) (k : ι → ℕ),
      (∀ i, w.QuietThrough (fun j => x i j) (k i)) →
      ∀ z : α → X,
      (∀ j j', (∀ i, x i j ≡ x i j' [ZMOD ((p.val : ℤ)^(k i))]) → z j = z j') →
      w.Quiet z


  /-- Quiet observed from A projections of integral payloads mod residue. -/
  quiet_mod {α ι X : Type} [Finite α] {w : World S p α} :
    w.Forward → ∀ (x : ι → α → Cp p), (∀ i j, ‖x i j‖ ≤ 1) →
      ∀ (F : Frame S), (∀ i (b : Band),
        w.N ((Word.leaf (x i)).cut F _ (F.slab_cell b)) < 1) →
      ∀ z : α → X,
      (∀ j j', (∀ i, ‖x i j - x i j'‖ < 1) → z j = z j') →
      w.Quiet z

/-- Tag transport placeholder -/
class TagRules (S : Scene) (p : Nat.Primes) : Prop where
  carries_tag {α β K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      {w : World S p α} {w' : World S p β} {F : Frame S} {U : Set F.M}
      {v : FinEmb K p} {n : ℕ} {x : α → 𝓞 K} {y : β → 𝓞 K} :
    w.Carries x w' y → IsCell U → HBd U →
      w.Tag F U v n x → w'.Tag F U v n y

end World

class WAPI : Prop where
  rules (S : Scene) (p : Nat.Primes) : World.Rules S p
  tagRules (S : Scene) (p : Nat.Primes) : World.TagRules S p

instance instWapiRules [h : WAPI] (S : Scene) (p : Nat.Primes) : World.Rules S p := h.rules S p
instance instWapiTagRules [h : WAPI] (S : Scene) (p : Nat.Primes) : World.TagRules S p := h.tagRules S p

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
-- === END OAI.NumberTheory.RankCircuits.WAPI ===

end Conjectures.Bsd.ShaAvInitialBaseV1
