import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Balanced
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Samples

namespace Packet.Cuspidal
open GlobalEis Function Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {G I Z : Type} {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}
  {lift : I → G → G} {tw : Family G} {J : G → Type} {move : ∀ g, J g → G}
  {s : Scale h U} {A : Data h w U lift tw move}

lemma Reflects.strips (r : Reflects A) (n : ℤ) :
    ∀ x : space h U, strip h (A.M x) n ∈ space h U := by
  apply induction
  · rw [map_zero,show strip h 0 n = (0 : G → ℂ) by funext g; simp [strip]]
    exact (space h U).zero_mem
  · intro x y hx hy
    rw [map_add,show strip h (A.M x + A.M y) n = strip h (A.M x) n + strip h (A.M y) n by
      funext g; simp only [strip,Pi.add_apply]; split <;> simp]
    exact (space h U).add_mem hx hy
  · intro c x hx
    rw [map_smul,show strip h (c • A.M x) n = c • strip h (A.M x) n by
      funext g; simp only [strip,Pi.smul_apply]; split <;> simp]
    exact (space h U).smul_mem c hx
  intro e f hf k
  have he : strip h (A.M (p h U f k)) n =
      strip h (fun g => A.M (p h U f (k + n - h g)) g) n := by
    funext g
    by_cases hg : h g = n <;> simp [strip,hg]
  rw [he]
  exact strip_mem h (r e f hf (k+n)) n

lemma Data.tail_M (A : Data h w U lift tw move) (s : Scale h U) (g : G) (x : space h U) :
    ∀ᶠ n in atBot, A.M (s.t n x) g = 0 := by
  have := A.fin g
  have hh : ∀ᶠ n in atBot, ∀ j, A.E (s.t n x) (move g j) = 0 :=
    eventually_all.mpr (fun _ => A.tail_E s _ _)
  have hx : ∀ᶠ n in atBot, x.val (s.act n g) = 0 :=
    by
      obtain ⟨b,hb⟩ := (finite_shifts s g x).bddBelow
      filter_upwards [eventually_lt_atBot b] with i hi
      by_contra hn
      exact hi.not_ge (hb hn)
  filter_upwards [hh,hx] with n hn hn'
  change (w g)⁻¹ * mean (fun j => A.E (s.t n x) (move g j)) - x.val (s.act n g) = 0
  simp only [hn,hn',mean,tsum_zero,mul_zero,sub_zero]

namespace Samples
variable (S : Samples s Z)

lemma dual (r : Reflects A) (x y : space h U) :
    S.form (A.M x) = S.form y.val ↔ A.M x = y.val := by
  refine ⟨fun he => sub_eq_zero.mp (S.separates ?_ ?_),fun e => congrArg S.form e⟩
  · intro n
    rw [show strip h (A.M x - y.val) n = strip h (A.M x) n - strip h y.val n by
      funext g; simp only [strip,Pi.sub_apply]; split <;> simp]
    exact (space h U).sub_mem (r.strips n x) (cut_stable n y)
  · rw [map_sub,he,sub_self]

lemma compact (x y : space h U) :
    HasFiniteSupport (fun i => S.form (s.t i x).val y) := by
  apply ((S.finite y).biUnion (fun j _ => finite_shifts s (S.pt j) x)).subset
  intro i hi
  by_contra hv
  apply hi
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro j
  by_cases hj : y.val (S.pt j) = 0
  · simp [hj]
  have he : (s.t i x).val (S.pt j) = 0 := by
    by_contra he
    exact hv (Set.mem_biUnion (show j ∈ support (fun k => y.val (S.pt k)) from hj) he)
  simp [he]

lemma win (x : space h U) (hx : x ∈ s.window) (y : space h U) (hy : y ∈ s.window)
    (n : ℤ) (hn : n ≠ 0) : S.form (s.t n x).val y = 0 := by
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro j
  by_cases hj : y.val (S.pt j) = 0
  · simp [hj]
  have he : (s.t n x).val (S.pt j) = 0 := by
    by_contra hz
    obtain ⟨h₁,h₂⟩ := window_support s y hy _ hj
    obtain ⟨h₃,h₄⟩ := window_support s x hx (s.act n (S.pt j)) hz
    rw [s.height] at h₃ h₄
    have hp : (0:ℤ) < s.d := by exact_mod_cast s.hd
    rcases lt_or_gt_of_ne hn with h|h
    · have := mul_le_mul_of_nonneg_left (show n ≤ -1 by omega) hp.le
      omega
    · have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega) hp.le
      omega
  simp [he]

lemma tail (A : Data h w U lift tw move) (x y : space h U) :
    ∀ᶠ i in atBot, S.form (A.M (s.t i x)) y = 0 := by
  filter_upwards [(S.finite y).eventually_all.mpr (fun j _ => A.tail_M s (S.pt j) x)] with i hi
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro j
  by_cases hj : y.val (S.pt j) = 0
  · simp [hj]
  · simp [hi j hj]

def model (hs : ∀ e, s.a (!e) = (s.a e)⁻¹) (r : Reflects A)
    (adj : ∀ x y, S.form (A.M x) y = conj (S.form (A.M y) x))
    (null : ∀ x, A.M x = -x.val → A.E x = 0) :
    Slices (space h U) G h w U where
  sys := {
    t := s.t
    t0 := s.zero_t
    tt := s.add_t
    F := S.form.comp (space h U).subtype
    L := S.form.comp A.M
    symF := S.hermitian
    symL := adj
    definite := S.definite
    translate := fun n x y => S.translate x.val y n
    hankel := by
      intro n x y
      change S.form (A.M (s.t n x)) y = S.form (A.M x) (s.t n y)
      rw [show A.M (s.t n x) = fun g => A.M x (s.act (-n) g) from
        funext (fun g => r.reversal s hs n g x),S.translate,neg_neg]
    compact := S.compact
    tail := S.tail A
    W := s.window
    window := S.win
    generate := s.generated }
  d := s.d
  hd := s.hd
  a := s.a
  ha := s.ha
  unit := s.unit
  view := (space h U).subtype
  faithful := Subtype.val_injective
  E := A.E
  M := A.M
  dual := S.dual r
  null := null
  packet := p h U
  cut := fun _ _ hf n g => congrFun (p_val hf h n) g
  period := fun _ _ hf => s.periodic hf
  reflected := r
  base := rfl

end Samples
end
end Packet.Cuspidal