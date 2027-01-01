import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Truncation

namespace Packet.Cuspidal
open GlobalEis Function
open scoped Classical ComplexConjugate
noncomputable section
variable {G I : Type} {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}

def strip (h : G → ℤ) (f : G → ℂ) (n : ℤ) : G → ℂ :=
  fun x => if h x = n then f x else 0

def space (h : G → ℤ) (U : Bool → Submodule ℂ (G → ℂ)) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {x | ∃ e f, f ∈ U e ∧ ∃ n, x = strip h f n}

lemma strip_mem (h : G → ℤ) {e : Bool} {f : G → ℂ} (hf : f ∈ U e) (n : ℤ) :
    strip h f n ∈ space h U := by
  apply Submodule.subset_span
  exact ⟨e,f,hf,n,rfl⟩

def p (h : G → ℤ) (U : Bool → Submodule ℂ (G → ℂ)) (f : G → ℂ) (n : ℤ) : space h U :=
  if a : strip h f n ∈ space h U then ⟨_,a⟩ else 0

lemma p_val {e : Bool} {f : G → ℂ} (hf : f ∈ U e) (h : G → ℤ) (n : ℤ) :
    (p h U f n).val = strip h f n := by
  unfold p
  rw [dite_eq_left (strip_mem h hf n)]

theorem induction {P : space h U → Prop} (z : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ c : ℂ, ∀ x, P x → P (c • x))
    (gen : ∀ e f, f ∈ U e → ∀ n, P (p h U f n)) : ∀ x, P x := by
  rintro ⟨x,hx⟩
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | zero => exact z
  | add x y hx hy px py => exact add ⟨x,hx⟩ ⟨y,hy⟩ px py
  | smul c x hx px => exact smul c ⟨x,hx⟩ px
  | mem x hx =>
    obtain ⟨e,f,hf,n,rfl⟩ := hx
    have eq : (⟨strip h f n,strip_mem h hf n⟩ : space h U) = p h U f n :=
      Subtype.ext (p_val hf h n).symm
    exact eq.symm ▸ gen e f hf n

structure Scale (h : G → ℤ) (U : Bool → Submodule ℂ (G → ℂ)) where
  d : ℕ
  hd : 0 < d
  a : Bool → ℂ
  ha : ∀ e, a e ≠ 0
  unit : ∀ e, conj (a e) = (a e)⁻¹
  act : ℤ → G → G
  zero : ∀ g, act 0 g = g
  plus : ∀ i j g, act i (act j g) = act (i+j) g
  height : ∀ i g, h (act i g) = h g - d*i
  phase : ∀ e f, f ∈ U e → ∀ i g, f (act i g) = (a e ^ i)⁻¹ * f g

namespace Scale
variable (s : Scale h U)

lemma stable (i : ℤ) : ∀ x : space h U, (fun g => x.val (s.act i g)) ∈ space h U := by
  apply induction
  · exact (space h U).zero_mem
  · exact fun _ _ hx hy => (space h U).add_mem hx hy
  · exact fun c _ hx => (space h U).smul_mem c hx
  intro e f hf n
  rw [p_val hf]
  have he : (fun g => strip h f n (s.act i g)) = (s.a e ^ i)⁻¹ • strip h f (n+s.d*i) := by
    funext g
    simp only [strip,s.height,s.phase e _ hf,Pi.smul_apply,smul_eq_mul,
      sub_eq_iff_eq_add,mul_ite,mul_zero]
  rw [he]
  exact (space h U).smul_mem _ (strip_mem h hf _)

def t (i : ℤ) : Module.End ℂ (space h U) where
  toFun x := ⟨_,s.stable i x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma zero_t (x : space h U) : s.t 0 x = x := by
  apply Subtype.ext
  funext g
  exact congrArg x.val (s.zero g)

lemma add_t (i j : ℤ) (x : space h U) : s.t i (s.t j x) = s.t (i+j) x := by
  apply Subtype.ext
  funext g
  exact congrArg x.val ((s.plus j i g).trans (by rw [add_comm]))

lemma periodic {e : Bool} {f : G → ℂ} (hf : f ∈ U e) (i n : ℤ) :
    p h U f (n+s.d*i) = s.a e ^ i • s.t i (p h U f n) := by
  apply Subtype.ext
  funext g
  change (p h U f (n+s.d*i)).val g = s.a e ^ i * (p h U f n).val (s.act i g)
  simp only [p_val hf,strip,s.height,s.phase e _ hf,sub_eq_iff_eq_add,mul_ite,
    mul_zero,mul_inv_cancel_left₀ (zpow_ne_zero _ (s.ha e))]

def window := Submodule.span ℂ {x | ∃ e f, f ∈ U e ∧ ∃ n : ℤ, 0 ≤ n ∧ n < s.d ∧ x = p h U f n}

lemma generated : Submodule.span ℂ {x | ∃ n u, u ∈ s.window ∧ x = s.t n u} = ⊤ := by
  apply top_unique
  let B := Submodule.span ℂ {x | ∃ n u, u ∈ s.window ∧ x = s.t n u}
  have all : ∀ x, x ∈ B := by
    apply induction B.zero_mem (fun _ _ => B.add_mem) (fun c _ => B.smul_mem c)
    intro e f hf n
    let i := n / s.d
    let r := n % s.d
    have hp : 0 < (s.d : ℤ) := by exact_mod_cast s.hd
    have hr : p h U f r ∈ s.window := by
      apply Submodule.subset_span
      exact ⟨e,f,hf,r,Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,rfl⟩
    rw [← show r + s.d*i = n from Int.emod_add_mul_ediv _ _,s.periodic hf i r]
    apply B.smul_mem
    apply Submodule.subset_span
    exact ⟨_,_,hr,rfl⟩
  exact fun x _ => all x

end Scale
end
end Packet.Cuspidal