import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Core

namespace Packet
open Function GlobalEis
open scoped Classical ComplexConjugate
noncomputable section
variable {D G I : Type} [AddCommGroup D] [Module ℂ D]
  {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}

/-- Data for incomplete series. No finiteness of the scattering quotient,
recurrence, or analytic continuation is assumed here. -/
structure Slices (D G : Type) [AddCommGroup D] [Module ℂ D]
    (h : G → ℤ) (w : G → ℂ) (U : Bool → Submodule ℂ (G → ℂ)) where
  sys : ShiftSpace D
  d : ℕ
  hd : 0 < d
  a : Bool → ℂ
  ha : ∀ e, a e ≠ 0
  unit : ∀ e, conj (a e) = (a e)⁻¹
  view : D →ₗ[ℂ] (G → ℂ)
  faithful : Injective view
  E : D →ₗ[ℂ] (G → ℂ)
  M : D →ₗ[ℂ] (G → ℂ)
  dual : ∀ x y, sys.L x = sys.F y ↔ M x = view y
  null : ∀ x, M x = -view x → E x = 0
  packet : (G → ℂ) → ℤ → D
  cut : ∀ e f, f ∈ U e → ∀ n g, view (packet f n) g = if h g = n then f g else 0
  period : ∀ e f, f ∈ U e → sys.Period (a e) d (packet f)
  reflected : ∀ e f, f ∈ U e → ∀ i : ℤ, (fun g => M (packet f (i - h g)) g) ∈ U (!e)
  base : sys.W = Submodule.span ℂ {x | ∃ e f, f ∈ U e ∧
    ∃ n : ℤ, 0 ≤ n ∧ n < d ∧ x = packet f n}

namespace Slices
open Filter
variable (A : Slices D G h w U)
  {J : G → Type} {lift : I → G → G} {tw : Family G} {move : ∀ g, J g → G}

def Matches (lift : I → G → G) (tw : Family G) (move : ∀ g, J g → G) :=
  (∀ e f, f ∈ U e → ∀ n g, A.E (A.packet f n) g = coeffAt h lift tw f g n) ∧
  (∀ g, Finite (J g)) ∧
  ∀ x g, mean (fun j => A.E x (move g j)) = w g * (A.view x g + A.M x g)

lemma shift {e : Bool} {f : G → ℂ} (hf : f ∈ U e) (i n : ℤ) :
    A.sys.t i (A.packet f n) = (A.a e ^ i)⁻¹ • A.packet f (n + A.d*i) := by
  rw [A.period e f hf i n,inv_smul_smul₀ (zpow_ne_zero _ (A.ha e))]

lemma on_packets (P : D → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ c : ℂ, ∀ x, P x → P (c • x))
    (test : ∀ e f, f ∈ U e → ∀ n, P (A.packet f n)) : ∀ x, P x := by
  intro x
  have hx : x ∈ Submodule.span ℂ {x | ∃ n u, u ∈ A.sys.W ∧ x = A.sys.t n u} := by
    rw [A.sys.generate]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => exact zero
  | add x y _ _ px py => exact add x y px py
  | smul c x _ px => exact smul c x px
  | mem x hx =>
    obtain ⟨i,u,hu,rfl⟩ := hx
    rw [A.base] at hu
    induction hu using Submodule.span_induction with
    | zero => rwa [map_zero]
    | add x y _ _ px py => rw [map_add]; exact add _ _ px py
    | smul c x _ px => rw [map_smul]; exact smul _ _ px
    | mem y hy =>
      obtain ⟨e,f,hf,n,_,_,rfl⟩ := hy
      rw [A.shift hf]
      exact smul _ _ (test e f hf _)

lemma negative {e : Bool} {f : G → ℂ} (hf : f ∈ U e) {n : ℤ} (hn : n ≤ 0) :
    A.sys.good.mkQ (A.packet f n) ∈ A.sys.outgoing := by
  have hp : (0 : ℤ) < A.d := by exact_mod_cast A.hd
  let r := n % A.d
  let i := n / A.d
  have he : r + A.d*i = n := Int.emod_add_mul_ediv _ _
  have hr : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hi : i ≤ 0 := by
    by_contra! hv
    have := mul_pos hp hv
    omega
  have hw : A.packet f r ∈ A.sys.W := by
    rw [A.base]
    apply Submodule.subset_span
    exact ⟨e,f,hf,r,hr,Int.emod_lt_of_pos _ hp,rfl⟩
  have hx : A.sys.good.mkQ (A.sys.t i (A.packet f r)) ∈ A.sys.layer i :=
    ⟨_,hw,rfl⟩
  apply (le_iSup_of_le i (le_iSup_of_le hi le_rfl) : A.sys.layer i ≤ A.sys.outgoing)
  rw [← he,A.period e f hf i r,map_smul]
  exact Submodule.smul_mem _ _ hx

lemma link {x y : D} (hxy : A.sys.Link x y) : A.M x = A.view y ∧ A.E x = A.E y := by
  have e := (A.dual x y).mp hxy.1
  refine ⟨e,sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  apply A.null
  rw [map_sub,map_sub,e,(A.dual y x).mp hxy.2,neg_sub]

lemma compact (g : G) : ∀ x, HasFiniteSupport (fun n => A.view (A.sys.t n x) g) := by
  apply A.on_packets
  · simp [HasFiniteSupport]
  · intro x y px py
    simp only [map_add,Pi.add_apply]
    exact px.add py
  · intro c x px
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    exact px.mul_right _
  intro e f hf n
  apply (Set.finite_singleton ((h g - n) / (A.d : ℤ))).subset
  intro i hi
  change i = _
  by_contra he
  apply hi
  have hh : h g ≠ n + (A.d : ℤ)*i := by
    intro h'
    apply he
    rw [h',add_sub_cancel_left,Int.mul_ediv_cancel_left _ (by exact_mod_cast A.hd.ne')]
  change A.view (A.sys.t i (A.packet f n)) g = 0
  rw [A.shift hf,map_smul,Pi.smul_apply,A.cut e _ hf,ite_eq_right hh,smul_zero]

lemma outgoing (hm : A.Matches lift tw move)
    (low : ∀ e f, f ∈ U e → lower h lift tw f) (g : G) :
    ∀ x, ∀ᶠ n in atBot, A.E (A.sys.t n x) g = 0 := by
  apply A.on_packets
  · simp
  · intro x y px py
    filter_upwards [px,py] with i hx hy
    rw [map_add,map_add,Pi.add_apply,hx,hy,add_zero]
  · intro c x px
    filter_upwards [px] with i hi
    rw [map_smul,map_smul,Pi.smul_apply,hi,smul_zero]
  intro e f hf n
  obtain ⟨b,hb⟩ := low e f hf g
  filter_upwards [eventually_le_atBot (min 0 (b-n-1))] with i hi
  have hi' : (A.d : ℤ)*i ≤ i := by
    simpa using (mul_le_mul_of_nonpos_right (show (1:ℤ) ≤ A.d by exact_mod_cast A.hd)
      (by omega : i ≤ 0))
  rw [A.shift hf,map_smul,Pi.smul_apply,hm.1 e _ hf,hb _ (by omega),smul_zero]

end Slices
end
end Packet