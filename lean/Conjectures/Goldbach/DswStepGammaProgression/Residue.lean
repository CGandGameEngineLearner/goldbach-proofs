import Conjectures.Goldbach.DswStepGammaProgression.Window

/- Kron -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

abbrev Sp (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) := WeightedC0 p I w
abbrev Arrow (p : ℕ) [Fact p.Prime] {I J : Type} (w : I → PosReal) (v : J → PosReal) :=
  Sp p w →L[ℂ_[p]] Sp p v
abbrev Endo (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) := Arrow p w w
def cross (w : I → PosReal) (v : J → PosReal) (k : I × J) := PosReal.mul (w k.1) (v k.2)
abbrev atom (p : ℕ) [Fact p.Prime] (w : I → PosReal) (i : I) : Sp p w := WeightedC0.single i 1

lemma product_zero {f : I → ℝ} {g : J → ℝ} {c d : ℝ}
    (hf : Tendsto f cofinite (𝓝 0)) (hg : Tendsto g cofinite (𝓝 0))
    (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ i, 0 ≤ g i)
    (hf₁ : ∀ i, f i ≤ c) (hg₁ : ∀ j, g j ≤ d) :
    Tendsto (fun k : I × J => f k.1*g k.2) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := |c|+|d|+1
  have hM : 0 < M := by unfold M;positivity
  have hδ := div_pos hε hM
  have h1 : {i | f i < ε/M}ᶜ.Finite := hf (Iio_mem_nhds hδ)
  have h2 : {i | g i < ε/M}ᶜ.Finite := hg (Iio_mem_nhds hδ)
  filter_upwards [(h1.prod h2).compl_mem_cofinite] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (hf₀ _) (hg₀ _))]
  by_cases hl : f k.1 < ε/M
  · exact (mul_le_mul_of_nonneg_left ((hg₁ _).trans (by
      unfold M;linarith [le_abs_self d,abs_nonneg c])) (hf₀ _)).trans_lt ((lt_div_iff₀ hM).mp hl)
  have hr : g k.2 < ε/M := by_contra fun hc => hk ⟨hl,hc⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((hf₁ _).trans (by
    unfold M;linarith [le_abs_self c,abs_nonneg d])) (hg₀ _)).trans_lt ((lt_div_iff₀ hM).mp hr)

def pair (x : Sp p w) (y : Sp p v) : Sp p (cross w v) where
  toFun k := x k.1 * y k.2
  tendsto_zero := by
    have h := product_zero x.tendsto_zero y.tendsto_zero
      (fun i => mul_nonneg (norm_nonneg _) (w i).2.le)
      (fun i => mul_nonneg (norm_nonneg _) (v i).2.le)
      x.term_le_norm y.term_le_norm
    refine h.congr' (Eventually.of_forall fun k => ?_)
    simp only [norm_mul,cross,PosReal.mul_val,WeightedC0.toFun_eq_coe,mul_mul_mul_comm]

lemma pair_apply (x : Sp p w) (y : Sp p v) (k : I × J) : pair x y k = x k.1*y k.2 := rfl

lemma norm_pair (x : Sp p w) (y : Sp p v) : ‖pair x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine (WeightedC0.norm_le_iff (by positivity)).mpr fun k => ?_
  rw [pair_apply,norm_mul,cross,PosReal.mul_val,mul_mul_mul_comm]
  exact mul_le_mul (x.term_le_norm _) (y.term_le_norm _)
    (mul_nonneg (norm_nonneg _) (v _).2.le) (norm_nonneg _)

lemma pair_atom (i : I) (j : J) :
    pair (atom p w i) (atom p v j) = atom p (cross w v) (i,j) := by
  apply WeightedC0.ext
  intro k
  by_cases hi : k.1=i <;> by_cases hj : k.2=j <;>
    simp [pair_apply,atom,WeightedC0.single,Prod.ext_iff,hi,hj]

lemma pair_bound (U : Arrow p w u) (V : Arrow p v t) (k : I × J) :
    ‖pair (U (atom p w k.1)) (V (atom p v k.2))‖ ≤
      ‖U‖ * ‖V‖ * (cross w v k).1 := by
  apply (norm_pair _ _).trans
  rw [cross,PosReal.mul_val,mul_mul_mul_comm]
  apply mul_le_mul _ _ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (w _).2.le)
  · simpa only [atom,WeightedC0.norm_single,norm_one,one_mul] using U.le_opNorm (atom p w k.1)
  · simpa only [atom,WeightedC0.norm_single,norm_one,one_mul] using V.le_opNorm (atom p v k.2)

def kron (U : Arrow p w u) (V : Arrow p v t) : Arrow p (cross w v) (cross u t) :=
  WeightedC0.mkCLM _ _ (by positivity) (pair_bound U V)

lemma bound (U : Arrow p w u) (V : Arrow p v t) : ‖kron U V‖ ≤ ‖U‖*‖V‖ :=
  WeightedC0.norm_mkCLM_le _ _ _ _

lemma on_atom (U : Arrow p w u) (V : Arrow p v t) (k : I × J) :
    kron U V (atom p (cross w v) k) =
      pair (U (atom p w k.1)) (V (atom p v k.2)) := by
  rw [kron,atom,WeightedC0.mkCLM_single,one_smul]

lemma entry (U : Arrow p w u) (V : Arrow p v t) (k : K × L) (i : I × J) :
    matrixEntry (kron U V) k i =
    matrixEntry U k.1 i.1 * matrixEntry V k.2 i.2 := by
  change kron U V (atom p _ i) k = _
  rw [on_atom];rfl

lemma nuclear {U : Arrow p w u} {V : Arrow p v t} (h : IsNuclear U) (k : IsNuclear V) :
    IsNuclear (kron U V) := by
  refine IsNuclear.of_tendsto_row_bound
    (fun i => mul_nonneg (rowSup_nonneg U i.1) (rowSup_nonneg V i.2)) ?_
    (product_zero h k (rowSup_nonneg U) (rowSup_nonneg V) (rowSup_le_norm U) (rowSup_le_norm V))
  intro i j
  rw [entry,norm_mul,cross,cross,PosReal.mul_val,PosReal.mul_val,mul_div_mul_comm,mul_mul_mul_comm]
  exact mul_le_mul (weighted_matrixEntry_le_rowSup U _ _) (weighted_matrixEntry_le_rowSup V _ _)
    (mul_nonneg (norm_nonneg _) (div_nonneg (t _).2.le (v _).2.le)) (rowSup_nonneg _ _)

lemma act (U : Arrow p w u) (V : Arrow p v t) (x : Sp p w) (y : Sp p v) :
    kron U V (pair x y) = pair (U x) (V y) := by
  apply WeightedC0.ext
  intro i
  have hs := summable_matrixEntry_mul (kron U V) (pair x y) i
  rw [apply_eq_tsum_matrixEntry,hs.tsum_prod,pair_apply,apply_eq_tsum_matrixEntry U,
    apply_eq_tsum_matrixEntry V,← tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [entry,pair_apply,mul_mul_mul_comm]

lemma comp (U : Arrow p w u) (V : Arrow p v t) (F : Arrow p u g) (G : Arrow p t e) :
    (kron F G).comp (kron U V) = kron (F.comp U) (G.comp V) := by
  apply ext_single
  intro i
  rw [ContinuousLinearMap.comp_apply,show WeightedC0.single i (1:ℂ_[p]) =
    atom p (cross w v) i from rfl,on_atom,act,on_atom]
  rfl

lemma mul (U F : Endo p w) (V G : Endo p v) :
    kron U V * kron F G = kron (U*F) (V*G) := comp F G U V

lemma trace {U : Endo p w} {V : Endo p v} (hu : IsNuclear U) (hv : IsNuclear V) :
    nuclearTrace (kron U V) = nuclearTrace U * nuclearTrace V := by
  rw [nuclearTrace_def,(nuclear hu hv).summable_diag.tsum_prod,nuclearTrace_def,
    nuclearTrace_def,← tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun j => entry _ _ _ _

lemma by_entries {U V : Arrow p w u} (h : ∀ i j, matrixEntry U i j = matrixEntry V i j) :
    U = V := ext_single fun j => WeightedC0.ext fun i => h i j

lemma one : kron (1 : Endo p w) (1 : Endo p v) = 1 := by
  apply ext_single
  rintro ⟨i,j⟩
  simpa only [one_apply_eq_self,pair_atom,atom] using
    on_atom (1 : Endo p w) (1 : Endo p v) (i,j)

lemma power (U : Endo p w) (V : Endo p v) (n : ℕ) :
    kron U V ^ n = kron (U^n) (V^n) := by
  induction n with
  | zero => simp only [pow_zero,one]
  | succ n ih => rw [pow_succ,ih,mul,pow_succ,pow_succ]

lemma sum_left {A : Type} (s : Finset A) (U : A → Arrow p w u) (V : Arrow p v t) :
    kron (∑ a ∈ s,U a) V = ∑ a ∈ s,kron (U a) V := by
  apply by_entries;intro i j
  rw [entry]
  simp only [matrixEntry,sum_apply,WeightedC0.sum_apply,sum_mul]
  exact sum_congr rfl (fun a _ => (entry _ _ _ _).symm)

lemma sum_right {A : Type} (s : Finset A) (U : Arrow p w u) (V : A → Arrow p v t) :
    kron U (∑ a ∈ s,V a) = ∑ a ∈ s,kron U (V a) := by
  apply by_entries;intro i j
  rw [entry]
  simp only [matrixEntry,sum_apply,WeightedC0.sum_apply,mul_sum]
  exact sum_congr rfl (fun a _ => (entry _ _ _ _).symm)

lemma scalar_left (a : ℂ_[p]) (U : Arrow p w u) (V : Arrow p v t) :
    kron (a • U) V = a • kron U V := by
  apply by_entries;intro i j
  rw [entry]
  change matrixEntry (a • U) _ _ * _ = a * matrixEntry (kron U V) _ _
  rw [entry]
  exact mul_assoc _ _ _

lemma scalar_right (a : ℂ_[p]) (U : Arrow p w u) (V : Arrow p v t) :
    kron U (a • V) = a • kron U V := by
  apply by_entries;intro i j
  rw [entry]
  change _ * matrixEntry (a • V) _ _ = a * matrixEntry (kron U V) _ _
  rw [entry]
  exact mul_left_comm _ _ _
end GammaProg.Joint
end
end

/- Pencil -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

variable {B A C : Type} {Q M n : ℕ}
namespace PolesLemmas

lemma size_power {W : Window p B} (h : W.Size Q) (hn : 0 < n) :
    W.Size (Q^n) := by
  refine ⟨one_lt_pow₀ h.big hn.ne',?_,?_⟩
  · rw [Nat.cast_pow,norm_pow]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (norm_nonneg _) (W.small h).le hn.ne') W.pos.le).trans h.small
  · intro b
    induction n,hn using Nat.le_induction with
    | base => rw [pow_one,h.fixed]
    | succ n hn ih => rw [pow_succ,pow_mul,ih,h.fixed]

end PolesLemmas

structure Family (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) (A : Type) where
  ex : A → ℕ
  op : A → Endo p w
  nu : ∀ a, IsNuclear (op a)

namespace Family
variable (F : Family p w A)

def stack (G : Family p w C) (Q : ℕ) : Family p w (A × C) where
  ex k := F.ex k.1 + Q * G.ex k.2
  op k := G.op k.2 * F.op k.1
  nu k := (G.nu k.2).comp_right (F.op k.1)

def pairWith (G : Family p v C) : Family p (cross w v) (A × C) where
  ex k := F.ex k.1 + G.ex k.2
  op k := kron (F.op k.1) (G.op k.2)
  nu k := nuclear (F.nu k.1) (G.nu k.2)

variable [Fintype A] [Fintype C]
def atPoint (x : ℂ_[p]) : Endo p w := ∑ a, x ^ F.ex a • F.op a

lemma at_nuc (x : ℂ_[p]) : IsNuclear (F.atPoint x) :=
  sum_nuclear _ _ fun a => (F.nu a).smul _

lemma at_stack (G : Family p w C) (Q : ℕ) (x : ℂ_[p]) :
    (F.stack G Q).atPoint x = G.atPoint (x^Q) * F.atPoint x := by
  simp only [atPoint,stack,Fintype.sum_prod_type,pow_add,pow_mul]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (x^F.ex a)]

lemma at_pair (G : Family p v C) (x : ℂ_[p]) :
    (F.pairWith G).atPoint x = kron (F.atPoint x) (G.atPoint x) := by
  simp only [atPoint,pairWith,Fintype.sum_prod_type,pow_add,sum_left,sum_right,
    scalar_left,scalar_right,Finset.smul_sum,smul_smul,mul_comm (x^G.ex _)]
  rw [sum_comm]

def global (W : Window p B) (Q : ℕ) : Endo p (cross W.w w) :=
  ∑ a, kron (W.twist Q (F.ex a)) (F.op a)

lemma global_stack (G : Family p w C) (W : Window p B) (h : W.Size Q) (M : ℕ) :
    (F.stack G Q).global W (Q*M) = G.global W M * F.global W Q := by
  simp only [global,stack,Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun b _ => by rw [mul,W.compose h]

def sampled (Q : ℕ) (x : ℂ_[p]) : ℕ → Endo p w
  | 0 => 1
  | n+1 => F.atPoint (x^(Q^n)) * sampled Q x n

lemma sampled_pair (G : Family p v C) (Q : ℕ) (x : ℂ_[p]) (n : ℕ) :
    (F.pairWith G).sampled Q x n = kron (F.sampled Q x n) (G.sampled Q x n) := by
  induction n with
  | zero => rw [sampled,sampled,sampled,one]
  | succ n ih => rw [sampled,ih,at_pair,mul,sampled,sampled]

lemma sampled_nuclear (Q : ℕ) (x : ℂ_[p]) (hn : 0 < n) : IsNuclear (F.sampled Q x n) := by
  rcases n with _|n
  · omega
  rw [sampled]
  exact (F.at_nuc _).comp_right _

lemma sampled_fixed {x : ℂ_[p]} (hx : x^Q=x) (n : ℕ) :
    F.sampled Q x n = F.atPoint x ^ n := by
  have he (i : ℕ) : x^(Q^i)=x := by
    induction i with
    | zero => rw [pow_zero,pow_one]
    | succ i ih => rw [pow_succ,pow_mul,ih,hx]
  induction n with
  | zero => rw [sampled,pow_zero]
  | succ n ih => rw [sampled,he,ih,pow_succ']

lemma expand (W : Window p B) (h : W.Size Q) (hn : 0 < n) :
    ∃ (D : Type) (_ : Fintype D) (G : Family p w D),
      G.global W (Q^n) = F.global W Q ^ n ∧ ∀ x, G.atPoint x = F.sampled Q x n := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨A,inferInstance,F,?_,fun x => ?_⟩
    · simp only [pow_one]
    · rw [sampled,sampled,pow_zero,pow_one,mul_one]
  | succ n hn ih =>
    obtain ⟨D,hD,G,hg,ht⟩ := ih
    refine ⟨D × A,inferInstance,G.stack F (Q^n),?_,fun x => ?_⟩
    · rw [pow_succ,G.global_stack F W (PolesLemmas.size_power h hn),hg,pow_succ']
    · rw [at_stack,ht,sampled]

variable [Fintype B]

lemma global_nuclear (W : Window p B) (h : W.Size Q) : IsNuclear (F.global W Q) :=
  sum_nuclear _ _ fun a => nuclear (W.twist_nuclear h _) (F.nu a)

lemma measure {X : Type} [Fintype X] (W : Window p B) (h : W.Size Q) (f : X → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q-1 ∣ a then (Q:ℂ_[p])-1 else 0) :
    ((Q:ℂ_[p])-1) * nuclearTrace (F.global W Q) =
      ∑ x, nuclearTrace (F.atPoint (f x)) - ∑ b, nuclearTrace (F.atPoint (W.z b)) := by
  rw [global,trace_sum _ _ (fun a => nuclear (W.twist_nuclear h _) (F.nu a)),mul_sum]
  have hh (x : ℂ_[p]) : nuclearTrace (F.atPoint x) = ∑ a, x^F.ex a * nuclearTrace (F.op a) := by
    rw [atPoint,trace_sum _ _ (fun a => (F.nu a).smul _)]
    simp only [nuclearTrace_smul]
  simp only [hh]
  rw [sum_comm (s:=univ (α:=X)),sum_comm (s:=univ (α:=B)),← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [trace (W.twist_nuclear h _) (F.nu a),← mul_assoc,W.trace h,← sum_mul,← sum_mul,
    orth,sub_mul]

theorem transfer {X : Type} [Fintype X] (W : Window p B) (h : W.Size Q)
    (hn : 0 < n) (f : X → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q^n-1 ∣ a then ((Q^n:ℕ):ℂ_[p])-1 else 0) :
    (((Q^n:ℕ):ℂ_[p])-1) * nuclearTrace (F.global W Q ^ n) =
      ∑ x, nuclearTrace (F.sampled Q (f x) n) - ∑ b, nuclearTrace (F.sampled Q (W.z b) n) := by
  obtain ⟨D,hD,G,hg,ht⟩ := F.expand W h hn
  simpa only [ht,hg] using G.measure W (PolesLemmas.size_power h hn) f orth

lemma transfer_pair {X : Type} [Fintype X] (G : Family p v C) (W : Window p B) (h : W.Size Q)
    (hn : 0 < n) (f : X → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q^n-1 ∣ a then ((Q^n:ℕ):ℂ_[p])-1 else 0) :
    (((Q^n:ℕ):ℂ_[p])-1) * nuclearTrace ((F.pairWith G).global W Q ^ n) =
      ∑ x, nuclearTrace (F.sampled Q (f x) n) * nuclearTrace (G.sampled Q (f x) n) -
      ∑ b, nuclearTrace (F.sampled Q (W.z b) n) * nuclearTrace (G.sampled Q (W.z b) n) := by
  rw [transfer _ W h hn f orth]
  have he (x : ℂ_[p]) : nuclearTrace ((F.pairWith G).sampled Q x n) =
      nuclearTrace (F.sampled Q x n) * nuclearTrace (G.sampled Q x n) := by
    rw [sampled_pair,trace (F.sampled_nuclear Q x hn) (G.sampled_nuclear Q x hn)]
  simp only [he]

omit [Fintype B] in
theorem tensors {k : ℕ} (hk : 0 < k) :
    ∃ (J : Type) (v : J → PosReal) (D : Type) (_ : Fintype D)
      (G : Family p v D), ∀ (x : ℂ_[p]) (n : ℕ), 0 < n →
        nuclearTrace (G.sampled Q x n) = nuclearTrace (F.sampled Q x n) ^ k := by
  induction k,hk using Nat.le_induction with
  | base => exact ⟨I,w,A,inferInstance,F,fun x n _ => (pow_one _).symm⟩
  | succ k hk ih =>
    obtain ⟨J,v,D,hD,G,he⟩ := ih
    refine ⟨J × I,cross v w,D × A,inferInstance,G.pairWith F,fun x n hn => ?_⟩
    rw [sampled_pair,trace (G.sampled_nuclear _ _ hn) (F.sampled_nuclear _ _ hn),he x n hn,pow_succ]
end Family
end GammaProg.Joint
end
end

/- JointDual -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

lemma by_atoms {F G : Sp p w →L[ℂ_[p]] V}
    (h : ∀ i, F (atom p w i) = G (atom p w i)) : F = G := by
  apply ContinuousLinearMap.ext
  intro x
  have hf := (WeightedC0.hasSum_single x).map F.toLinearMap.toAddMonoidHom F.continuous
  have hg := (WeightedC0.hasSum_single x).map G.toLinearMap.toAddMonoidHom G.continuous
  refine (hf.congr_fun ?_).unique hg
  intro i
  have he : WeightedC0.single (w:=w) i (x i) = x i • atom p w i := by
    rw [atom,← WeightedC0.single_smul,mul_one]
  change G (WeightedC0.single i (x i)) = F (WeightedC0.single i (x i))
  rw [he,map_smul,map_smul,h]

def left (y : Sp p v) : Sp p w →L[ℂ_[p]] Sp p (cross w v) :=
  LinearMap.mkContinuous
    { toFun := fun x => pair x y
      map_add' := fun x z => by
        apply WeightedC0.ext;intro k
        simp only [pair_apply,WeightedC0.add_apply,add_mul]
      map_smul' := fun c x => by
        apply WeightedC0.ext;intro k
        simp only [pair_apply,WeightedC0.smul_apply,RingHom.id_apply,mul_assoc] }
    ‖y‖ fun x => (norm_pair x y).trans_eq (mul_comm _ _)

def right (x : Sp p w) : Sp p v →L[ℂ_[p]] Sp p (cross w v) :=
  LinearMap.mkContinuous
    { toFun := fun y => pair x y
      map_add' := fun y z => by
        apply WeightedC0.ext;intro k
        simp only [pair_apply,WeightedC0.add_apply,mul_add]
      map_smul' := fun c y => by
        apply WeightedC0.ext;intro k
        simp only [pair_apply,WeightedC0.smul_apply,RingHom.id_apply,mul_left_comm] }
    ‖x‖ (norm_pair x)

lemma left_apply (x : Sp p w) (y : Sp p v) :
    left y x = pair x y := rfl

lemma right_apply (x : Sp p w) (y : Sp p v) :
    right x y = pair x y := rfl

lemma by_pairs {F G : Sp p (cross w v) →L[ℂ_[p]] V}
    (h : ∀ x y, F (pair x y) = G (pair x y)) : F = G := by
  apply by_atoms
  rintro ⟨i,j⟩
  rw [← pair_atom,h]

lemma by_left {F G : Sp p (cross w v) →L[ℂ_[p]] V}
    (h : ∀ i y, F (pair (atom p w i) y) = G (pair (atom p w i) y)) : F = G := by
  apply by_atoms
  rintro ⟨i,j⟩
  rw [← pair_atom,h]
end

abbrev Dual (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) := Sp p w →L[ℂ_[p]] ℂ_[p]

lemma sum_dual {f : I → ℂ_[p]} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C * (w i).1) (x : Sp p w) :
    Summable (fun i => x i * f i) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (f:=fun i => ‖x i * f i‖) (g:=fun i => C * (‖x i‖ * (w i).1))
    (fun _ => norm_nonneg _) (fun i => ?_) ?_
  · rw [norm_mul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
  simpa only [mul_zero,WeightedC0.toFun_eq_coe] using x.tendsto_zero.const_mul C

def lift {f : I → ℂ_[p]} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C * (w i).1) : Dual p w :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, x i * f i
      map_add' := fun x y => by
        simp only [WeightedC0.add_apply,add_mul]
        exact (sum_dual hf x).tsum_add (sum_dual hf y)
      map_smul' := fun c x => by
        simp only [WeightedC0.smul_apply,mul_assoc,RingHom.id_apply,smul_eq_mul,tsum_mul_left] }
    C fun x => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg hC (norm_nonneg x)) fun i => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)).trans
          ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left (x.term_le_norm i) hC))

lemma lift_atom {f : I → ℂ_[p]} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C * (w i).1)
    (i : I) : lift hC hf (atom p w i) = f i := by
  change ∑' j, atom p w i j * f j = f i
  rw [tsum_eq_single i]
  · rw [atom,WeightedC0.single_apply_same,one_mul]
  intro j hj
  rw [atom,WeightedC0.single_apply_ne hj,zero_mul]

theorem from_rows {R : I → Dual p v} {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ i, ‖R i‖ ≤ C * (w i).1) :
    ∃ F : Dual p (cross w v), ∀ i y, F (pair (atom p w i) y) = R i y := by
  let f (k : I × J) := R k.1 (atom p v k.2)
  have hf (k : I × J) : ‖f k‖ ≤ C * (cross w v k).1 := by
    refine ((R k.1).le_opNorm _).trans ?_
    rw [atom,WeightedC0.norm_single,norm_one,one_mul,cross,PosReal.mul_val,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr k.1) (v _).2.le
  refine ⟨lift hC hf,fun i => ?_⟩
  have he : (lift hC hf).comp (right (atom p w i)) = R i := by
    apply by_atoms
    intro j
    rw [ContinuousLinearMap.comp_apply,right_apply,pair_atom,lift_atom]
  exact fun y => DFunLike.congr_fun he y

lemma dual_pair (F : Dual p w) (G : Dual p v) :
    ∃ H : Dual p (cross w v), ∀ x y, H (pair x y) = F x * G y := by
  let R (i : I) := F (atom p w i) • G
  have hr (i : I) : ‖R i‖ ≤ ‖F‖ * ‖G‖ * (w i).1 := by
    rw [show R i = _ from rfl,norm_smul,mul_right_comm ‖F‖]
    refine mul_le_mul_of_nonneg_right ((F.le_opNorm _).trans_eq ?_) (norm_nonneg _)
    rw [atom,WeightedC0.norm_single,norm_one,one_mul]
  obtain ⟨H,hH⟩ := from_rows (by positivity) hr
  refine ⟨H,fun x y => ?_⟩
  have he : H.comp (left y) = G y • F := by
    apply by_atoms
    intro i
    rw [ContinuousLinearMap.comp_apply,left_apply,hH,smul_apply,smul_eq_mul,mul_comm]
    rfl
  simpa only [ContinuousLinearMap.comp_apply,left_apply,smul_apply,smul_eq_mul,mul_comm]
    using DFunLike.congr_fun he x
end GammaProg.Joint
end
end

/- Covariance -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

open Mahler
variable {Q M b m n : ℕ} {A B C : Type}

lemma wide {D : Endo p w} {b n : ℕ} (h : ‖D‖ ≤ 1) (hn : n ≤ p^b) (a : ℕ) :
    ‖weight (digit D (p^b) a) n‖ ≤ 1 := by
  let Y := D + ((a / p^b:ℕ):ℂ_[p]) • (1:Endo p w)
  have hY : ‖Y‖ ≤ 1 := by
    refine (op_ultra _ _).trans (max_le h ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      ContinuousLinearMap.norm_id_le
  have he : digit D (p^b) a = digit Y (p^b) (a % p^b) := by
    simp only [Y,digit,smul_add,smul_smul,add_assoc,← add_smul,← Nat.cast_mul,← Nat.cast_add,
      Nat.div_add_mod]
  rw [he]
  exact weight_bound hY (Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)) hn

def joint (D : Endo p w) (H : Endo p v) :=
  kron D (1:Endo p v) + kron (1:Endo p w) H

lemma one_bound {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hle : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hle

lemma joint_norm {D : Endo p w} {H : Endo p v} (h : ‖D‖ ≤ 1) (k : ‖H‖ ≤ 1) :
    ‖joint D H‖ ≤ 1 := by
  refine (op_ultra _ _).trans (max_le ((bound _ _).trans ?_) ((bound _ _).trans ?_))
  · exact one_bound h (norm_nonneg _) ContinuousLinearMap.norm_id_le
  exact one_bound ContinuousLinearMap.norm_id_le (norm_nonneg _) k

lemma joint_apply (D : Endo p w) (H : Endo p v) (x : Sp p w) (y : Sp p v) :
    joint D H (pair x y) = pair (D x) y + pair x (H y) := by
  rw [joint,add_apply,act,act,one_apply_eq_self,one_apply_eq_self]

namespace Family
variable {F : Family p w A} {G : Family p v C} {D : Endo p w} {Y : Endo p v}

structure Covariant (F : Family p w A) (Q : ℕ) (D : Endo p w) : Prop where
  norm : ‖D‖ ≤ 1
  short : ∀ a, ‖F.op a‖ ≤ 1
  rule : ∀ a x, F.op a (D x) = digit D Q (F.ex a) (F.op a x)

lemma Covariant.stack {G : Family p w C} (h : F.Covariant Q D) (k : G.Covariant M D) :
    (F.stack G Q).Covariant (Q*M) D := by
  refine ⟨h.norm,fun a => ?_,fun a x => ?_⟩
  · exact (norm_mul_le _ _).trans (one_bound (k.short _) (norm_nonneg _) (h.short _))
  simp only [Family.stack,mul_apply_eq_comp,h.rule,digit,add_apply,smul_apply,one_apply_eq_self,
    map_add,map_smul,k.rule,Nat.cast_add,Nat.cast_mul]
  module

lemma Covariant.product (h : F.Covariant Q D) (k : G.Covariant Q Y) :
    (F.pairWith G).Covariant Q (joint D Y) := by
  refine ⟨joint_norm h.norm k.norm,fun a =>
    (bound _ _).trans (one_bound (h.short _) (norm_nonneg _) (k.short _)),fun a x => ?_⟩
  have he : ((F.pairWith G).op a).comp (joint D Y) =
      (digit (joint D Y) Q ((F.pairWith G).ex a)).comp ((F.pairWith G).op a) := by
    apply by_pairs
    intro r s
    simp only [ContinuousLinearMap.comp_apply,joint_apply,map_add,pairWith,act,h.rule,k.rule,
      digit,add_apply,smul_apply,one_apply_eq_self,Nat.cast_add]
    apply WeightedC0.ext
    intro i
    simp only [WeightedC0.add_apply,WeightedC0.smul_apply,pair_apply]
    ring
  exact DFunLike.congr_fun he x

variable [Fintype A] {φ : Dual p w} {z : ℂ_[p]}

def Eigen (F : Family p w A) (φ : Dual p w) (z : ℂ_[p]) :=
  ∀ x, φ (F.atPoint 1 x) = z * φ x

lemma Covariant.sup (h : F.Covariant (p^b) D) (he : F.Eigen φ z) (hn : n ≤ p^b) (x : Sp p w) :
    ‖z * φ (weight D n x)‖ ≤ ‖φ‖ * ‖x‖ := by
  rw [← he]
  simp only [atPoint,one_pow,one_smul,sum_apply,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro a _
  rw [Mahler.pass (h.rule a)]
  refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hc := (F.op a).le_of_opNorm_le (h.short a) x
  have hh := (weight _ _).le_of_opNorm_le (wide h.norm hn (F.ex a)) (F.op a x)
  rw [one_mul] at hc hh
  exact hh.trans hc

lemma Covariant.bound_power (h : F.Covariant (p^b) D) (he : F.Eigen φ z)
    (hj : 0 < m) (hn : n ≤ p^(b*m)) (x : Sp p w) :
    ‖z^m * φ (weight D n x)‖ ≤ ‖φ‖ * ‖x‖ := by
  have hs : ∃ (C : Type) (_ : Fintype C) (G : Family p w C),
      G.Covariant (p^(b*m)) D ∧ G.Eigen φ (z^m) := by
    clear hn
    induction m,hj using Nat.le_induction with
    | base => rw [show Nat.succ 0 = 1 from rfl,mul_one,pow_one];exact ⟨A,inferInstance,F,h,he⟩
    | succ m hm ih =>
      obtain ⟨C,hC,G,hg,hh⟩ := ih
      refine ⟨C × A,inferInstance,G.stack F (p^(b*m)),?_,fun x => ?_⟩
      · rw [Nat.mul_succ,pow_add];exact hg.stack h
      rw [at_stack,one_pow,mul_apply_eq_comp,he,hh,pow_succ',mul_assoc]
  obtain ⟨C,hC,G,hg,hh⟩ := hs
  exact hg.sup hh hn x

lemma Covariant.from_power (h : F.Covariant (p^b) D) (he : F.Eigen φ z)
    (hz : z ≠ 0) (hj : 0 < m) (hn : n ≤ p^(b*m)) :
    ‖φ.comp (weight D n)‖ ≤ ‖φ‖ * (‖z‖⁻¹)^m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  rw [ContinuousLinearMap.comp_apply,mul_right_comm,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) _),mul_comm _ (‖z‖^m),← norm_pow,← norm_mul]
  exact h.bound_power he hj hn x

lemma Covariant.polynomial (h : F.Covariant (p^b) D) (he : F.Eigen φ z) (hz : z ≠ 0) (hb : 0 < b) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖φ.comp (weight D n)‖ ≤ C * n ^ k := by
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt hb.ne'
  have hq' : (1:ℝ) < (p^b:ℕ) := by exact_mod_cast hq
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖z‖⁻¹) hq'
  refine ⟨‖φ‖ * ‖z‖⁻¹,k,by positivity,fun n hn => ?_⟩
  have hl : n ≤ p^(b*((Nat.log (p^b) n).succ)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hq n).le
  refine (h.from_power he hz (Nat.succ_pos _) hl).trans ?_
  rw [pow_succ',← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hk.le _).trans ?_
  rw [pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self (p^b) hn.ne') _

open Filter Topology
lemma Covariant.decay (h : F.Covariant (p^b) D) (he : F.Eigen φ z) (hz : z ≠ 0) (hb : 0 < b)
    {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    Tendsto (fun n : ℕ => ‖φ.comp (weight D n)‖ * r^n) atTop (𝓝 0) := by
  obtain ⟨C,k,hC,hb'⟩ := h.polynomial he hz hb
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k hr hl).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb' n hn) (pow_nonneg hr _)

lemma Covariant.continuous (h : F.Covariant (p^b) D) (he : F.Eigen φ z) (hz : z ≠ 0)
    (hb : 0 < b) (W : Window p B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, ‖φ.comp (weight D i)‖ ≤ C * W.r^i := by
  have ht := h.decay he hz hb (inv_nonneg.mpr W.pos.le) (inv_lt_one_of_one_lt₀ W.large)
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  refine ⟨max 0 C,le_max_left _ _,fun i => ?_⟩
  have hi : ‖φ.comp (weight D i)‖ * W.r⁻¹^i ≤ C := hC (Set.mem_range_self i)
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos W.pos i)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg W.pos.le _))
end Family
end GammaProg.Joint
end
end

/- Residue -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

open Mahler
variable {Q M b m n : ℕ} {A B C : Type}
variable {W : Window p B} {d : B} {D : Endo p w} {φ : Dual p w}
variable {F : Family p w A} {z : ℂ_[p]} {L : Dual p (cross W.w w)}

structure Residue (W : Window p B) (d : B) (D : Endo p w)
    (φ : Dual p w) (L : Dual p (cross W.w w)) : Prop where
  center : W.z d = 1
  value : ∀ (c : Option B) (i : ℕ) (x : Sp p w), L (pair (W.point c i) x) =
    if c = some d then φ (weight D i x) else 0

namespace Family
lemma Covariant.lift [Fintype A] (h : F.Covariant (p^b) D) (he : F.Eigen φ z)
    (hz : z ≠ 0) (hb : 0 < b) (hd : W.z d = 1) :
    ∃ L, Residue W d D φ L := by
  obtain ⟨C,hC,hb'⟩ := h.continuous he hz hb W
  let R (k : Option B × ℕ) : Dual p w :=
    if k.1 = some d then φ.comp (weight D k.2) else 0
  have hr (k) : ‖R k‖ ≤ C * (W.w k).1 := by
    unfold R
    split
    · exact hb' _
    rw [norm_zero]; exact mul_nonneg hC (W.w _).2.le
  obtain ⟨L,hL⟩ := from_rows hC hr
  refine ⟨L,hd,fun c i x => ?_⟩
  change L (pair (atom p W.w (c,i)) x) = _
  rw [hL]
  simp only [R]
  split <;> rfl
end Family

namespace Residue

lemma nonzero (h : Residue W d D φ L) (hφ : φ ≠ 0) : L ≠ 0 := by
  intro hl
  apply hφ
  apply ContinuousLinearMap.ext
  intro x
  have he := h.value (some d) 0 x
  rw [ite_eq_left rfl,weight_zero,hl,zero_apply] at he
  exact he.symm

lemma geom (h : Residue W d D φ L) (Q a i : ℕ) (x : Sp p w) :
    L (pair (W.twist Q a (W.point none i)) x) = 0 := by
  rw [Window.twist,mul_apply_eq_comp,Window.shift_poly,Window.U_point,Window.image]
  split
  · rw [h.value,ite_eq_right (by simp)]
  rw [← left_apply,map_zero,map_zero]

lemma polar (h : Residue W d D φ L) (Q a i : ℕ) (c : B) (x : Sp p w) :
    L (pair (W.twist Q a (W.point (some c) i)) x) =
      if some c = some d then φ (takeJet ℂ_[p] Q a i (fun j => weight D j x)) else 0 := by
  induction a generalizing i with
  | zero =>
    rw [Window.twist,pow_zero,mul_one,Window.U_point,Window.image,← left_apply]
    simp only [takeJet,map_sum,map_smul,left_apply,h.value]
    split <;> simp_all only [smul_zero,sum_const_zero]
  | succ a ih =>
    rw [Window.twist,pow_succ,← mul_assoc,mul_apply_eq_comp,← Window.twist,Window.shift_point]
    cases i with
    | zero =>
      rw [Window.step,map_add,map_smul,← left_apply,map_add,map_smul,left_apply,left_apply,
        map_add,map_smul,h.geom,ih,initial,initial,add_zero]
      split
      · next he => rw [Option.some.inj he,h.center,one_smul]
      rw [smul_zero]
    | succ i =>
      rw [Window.step,map_smul,map_add,← left_apply,map_smul,map_add,left_apply,left_apply,
        map_smul,map_add,ih,ih,collect,map_add]
      split
      · next he => rw [Option.some.inj he,h.center,one_smul,add_comm]
      rw [add_zero,smul_zero]

lemma twisted (h : Residue W d D φ L) (k : F.Covariant (p^b) D)
    (a : A) (c : Option B) (i : ℕ) (x : Sp p w) :
    L (kron (W.twist (p^b) (F.ex a)) (F.op a) (pair (W.point c i) x)) =
      if c = some d then φ (F.op a (weight D i x)) else 0 := by
  rw [act]
  cases c with
  | none => rw [h.geom,ite_eq_right (by simp)]
  | some c => rw [h.polar,transport D b (F.ex a) i (k.rule a)]

lemma eigen [Fintype A] (h : Residue W d D φ L) (k : F.Covariant (p^b) D) (he : F.Eigen φ z) :
    L.comp (F.global W (p^b)) = z • L := by
  apply by_left
  rintro ⟨c,i⟩ x
  change L (F.global W (p^b) (pair (W.point c i) x)) = z * L (pair (W.point c i) x)
  simp only [Family.global,sum_apply,map_sum,h.twisted k,h.value]
  split
  · rw [← he]
    simp only [Family.atPoint,one_pow,one_smul,sum_apply,map_sum]
  simp

lemma horizontal (h : Residue W d D φ L) :
    L.comp (joint W.H D) = 0 := by
  apply by_left
  rintro ⟨c,i⟩ x
  change L (joint W.H D (pair (W.point c i) x)) = 0
  rw [joint_apply,Window.H_point,map_add]
  cases c with
  | none =>
    rw [Window.tangent,← left_apply,map_smul,left_apply,map_smul,h.value,h.value]
    simp
  | some c =>
    rw [Window.tangent,← left_apply,map_neg,map_add,map_smul,map_smul,left_apply,left_apply,
      map_neg,map_add,map_smul,map_smul,h.value,h.value,h.value]
    split
    · have hc : weight D i (D x) = D (weight D i x) := by
        rw [weight,smul_apply,smul_apply,map_smul,
          GammaProg.Gauge.passive (X:=D) (Y:=D) (L:=D) (fun _ => rfl)]
      rw [hc,weight_succ,map_add,map_smul,map_smul,Nat.cast_succ,neg_add_cancel]
    simp
end Residue

open GammaProg.Gauge
namespace Residue
variable {U V : Arrow p v w} {Y : Endo p v}

lemma flat (hu : ∀ y, D (U y) = U (Y y)) (n : ℕ) (y : Sp p v) :
    weight D n (U y) = U (weight Y n y) := by
  rw [weight,weight,smul_apply,smul_apply,map_smul,passive hu]

lemma rising (hu : ∀ y, D (U y) = U (Y y) + U y) (n : ℕ) (y : Sp p v) :
    weight D (n+1) (U y) = U (weight Y (n+1) y) + U (weight Y n y) := by
  have ht : ((n+1:ℕ):ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [weight,smul_apply,map_smul,active hu,smul_add,smul_smul]
  rw [Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ ht,mul_one]

lemma passive_edge (h : Residue W d D φ L) (hu : ∀ y, D (U y) = U (Y y))
    (hv : ∀ y, D (V y) = V (Y y)) (he : ∀ y, φ (U y) = φ (V y)) :
    L.comp (kron (1:W.Endo) U) = L.comp (kron (1:W.Endo) V) := by
  apply by_left
  rintro ⟨c,i⟩ y
  change L (kron (1:W.Endo) U (pair (W.point c i) y)) = L (kron (1:W.Endo) V (pair (W.point c i) y))
  rw [act,act,one_apply_eq_self,h.value,h.value,flat hu,flat hv,he]

lemma active_edge (h : Residue W d D φ L) (hu : ∀ y, D (U y) = U (Y y) + U y)
    (hv : ∀ y, D (V y) = V (Y y)) (he : ∀ y, φ (U y) = φ (V y)) :
    L.comp (kron (1:W.Endo) U) = L.comp (kron W.shift V) := by
  apply by_left
  rintro ⟨c,i⟩ y
  change L (kron (1:W.Endo) U (pair (W.point c i) y)) = L (kron W.shift V (pair (W.point c i) y))
  rw [act,act,one_apply_eq_self,h.value,Window.shift_point]
  rcases c with _|c
  · rw [Window.step,h.value];simp
  cases i with
  | zero =>
    rw [Window.step,← left_apply,map_add,map_smul,left_apply,left_apply,map_add,map_smul,
      h.value,h.value,ite_eq_right (by simp : (none:Option B) ≠ some d),add_zero]
    split
    · next hc => rw [Option.some.inj hc,h.center,one_smul,weight_zero,weight_zero,he]
    rw [smul_zero]
  | succ i =>
    rw [Window.step,← left_apply,map_smul,map_add,left_apply,left_apply,map_smul,map_add,h.value,h.value]
    split
    · next hc =>
      rw [Option.some.inj hc,h.center,one_smul,rising hu,map_add,flat hv,flat hv,he,he]
    rw [add_zero,smul_zero]
end Residue

lemma HS_power (W : Window p B) (a : ℕ) :
    W.H * W.shift^a = W.shift^a * W.H + (a:ℂ_[p]) • W.shift^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,← mul_assoc,ih,add_mul,mul_assoc,W.HS,mul_add,smul_mul_assoc,
      ← mul_assoc,Nat.cast_succ,add_smul,one_smul]
    abel

lemma UH_twist (W : Window p B) (Q a : ℕ) :
    (Q:ℂ_[p]) • (W.H * W.twist Q a) =
      W.twist Q a * W.H + (a:ℂ_[p]) • W.twist Q a := by
  rw [Window.twist,← mul_assoc,← smul_mul_assoc,← W.UH,mul_assoc,HS_power,
    mul_add,← mul_assoc,mul_smul_comm]

lemma global_horizontal [Fintype A] (W : Window p B) (h : F.Covariant Q D) :
    F.global W Q * joint W.H D = (Q:ℂ_[p]) • (joint W.H D * F.global W Q) := by
  simp only [Family.global,sum_mul,mul_sum,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  apply by_pairs
  intro x y
  have he := DFunLike.congr_fun (UH_twist W Q (F.ex a)) x
  simp only [smul_apply,mul_apply_eq_comp,add_apply] at he
  rw [mul_apply_eq_comp,joint_apply,map_add,act,act,smul_apply,mul_apply_eq_comp,act,joint_apply,
    h.rule,digit,add_apply,smul_apply,smul_apply,one_apply_eq_self]
  apply WeightedC0.ext
  intro i
  have hi := DFunLike.congr_fun he i.1
  simp only [WeightedC0.add_apply,WeightedC0.smul_apply,pair_apply] at hi ⊢
  linear_combination -(F.op a y i.2) * hi
end GammaProg.Joint
end
end
