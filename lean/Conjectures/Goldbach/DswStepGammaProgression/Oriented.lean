import Conjectures.Goldbach.DswStepGammaProgression.GPTraces

noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

open GpFruit
variable [NeZero b]

lemma Regular.based (h : Regular b π α β) : Marked.Based π α β b :=
  ⟨h.distinct,h.roots,h.values,h.units⟩

lemma Regular.normalized (h : Regular b π α β) (hd : d ≤ n) :
    (measured b n d π α β : ℂ_[p]) =
      ((-1:ℂ_[p])^m * (Perm.sign π:ℤ) * (-1:ℂ_[p])^d) *
      ((Marked.wordSum n d b α β:ℂ_[p]) / (Marked.multiple n d:ℂ_[p])) := by
  obtain ⟨g,_,hs,hr,a,_,hv⟩ := h.polys (base p b) (base_card p b) n
  have hj (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, α j = z := by
    rw [hr,rootPoly_roots,bag,Multiset.mem_map]
    simp
  have hw : Marked.multiple n d * signedClass n d g a = Marked.wordSum n d b α β :=
    signedClass_words (base p b) (base_card p b) hd hs a α β hj
      (fun i => congrFun hv.symm i)
  rw [← hw,Int.cast_mul,mul_div_cancel_left₀ _ (Marked.multiple_ne p n d),← hv,
    measured_eq _ (base_card p b) hd hs a π α hj]
  simp only [Word.twist,Fintype.card_fin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

lemma cancel_parity (p t : ℕ) [Fact p.Prime] (hd : d < n) :
    (-1:ℂ_[p])^(t+1) * (-1:ℂ_[p])^d * (-1:ℂ_[p])^Marked.parity t n d = 1 := by
  have he : t+1+d+Marked.parity t n d = 2*(n*(t+1)) := by
    unfold Marked.parity
    rw [Nat.sub_mul,Nat.one_mul]
    have hle := Nat.mul_le_mul_right (t+1) (show 1 ≤ n by omega)
    rw [Nat.one_mul] at hle
    rw [Nat.mul_succ] at hle ⊢
    omega
  rw [← pow_add,← pow_add,he,pow_mul,neg_one_sq,one_pow]

variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

def sign (p : ℕ) [Fact p.Prime] (τ : Perm (Fin (t+1))) (n : ℕ) : ℂ_[p] :=
  ((Perm.sign τ:ℤ):ℂ_[p]) * Marked.twist τ n ℂ_[p]

lemma Regular.projected (h : Regular b τ x y) (hp : 2 ≤ p) (hd : d < n) :
    (measured b n d τ x y:ℂ_[p]) =
      sign p τ n * Marked.projected b n d τ x y := by
  rw [h.normalized hd.le,← Marked.projected_words hp hd.le hd h.based,sign]
  linear_combination ((Perm.sign τ:ℤ):ℂ_[p]) * Marked.twist τ n ℂ_[p] *
    Marked.projected b n d τ x y * cancel_parity p t hd

theorem Regular.projection (h : Regular b τ x y) (hp : 2 ≤ p) (hd : d < n)
    (j : ℕ) [NeZero j] :
    (signal b n d τ x y j:ℂ_[p]) =
    sign p τ n ^ j * Marked.projected (b*j) n d (τ^j) x y := by
  rw [signal_pos,(h.power j).projected hp hd,sign,sign,Marked.twist_pow,
    map_pow,Units.val_pow_eq_pow_val,Int.cast_pow,mul_pow]
