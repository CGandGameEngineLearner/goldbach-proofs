import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Setup

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap Polynomial
namespace Setup
variable {W : ℕ → Prop} (S : Setup W) {b e : ℕ} {t : ℤ} {w : Word} {p : Pt} {L : Tests}

lemma exact_at (he : S.D.Exact e w) :
    ∃ f : I → ℤ[X], ∀ T : ℤ, link S.X T e w (fun i => (f i).eval T) := by
  obtain ⟨x,y,z,hh⟩ := he
  obtain ⟨h0,h1,h2⟩ := exact_ids S.X e w x y z hh
  refine ⟨![x,y,z + Polynomial.X ^ S.X.d * (1+(e:ℤ[X])+x+y)],fun T => ?_⟩
  have hx := congrArg (Polynomial.eval T) h0
  have hy := congrArg (Polynomial.eval T) h1
  have hz := congrArg (Polynomial.eval T) h2
  simp only [eval_add,eval_mul,eval_natCast,SurfaceDigitLength.orb_eval] at hx hy hz
  refine ⟨hx,hy,?_⟩
  simp only [wnum,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_natCast,add_sub_cancel_right]
  exact hz

def checkT (e : ℕ) (w : Word) : ℤ := (S.c:ℤ)*(1+e+(w.length:ℤ))^S.r + S.t0
def valid (e : ℕ) (T : ℤ) (w : Word) := link S.X T e w (point S.X T e w)
lemma exact_check : S.valid e (S.checkT e w) w ↔ S.D.Exact e w := by
  have ht : (S.c:ℤ)*(1+e+(w.length:ℤ))^S.r < S.checkT e w := by unfold checkT;have := S.t2;omega
  constructor
  · intro h
    by_contra hn
    exact ht.not_ge (sol_nonexact_bound S.X S.lift h.1 h.2.1 h.2.2 hn)
  intro h
  obtain ⟨f,hf⟩ := S.exact_at h
  have hB := S.big (S.checkT e w) (by unfold checkT;exact le_add_of_nonneg_left (by positivity))
  unfold valid
  rw [(hf _).eq hB];exact hf _

lemma lift_digit (hb : 2 ≤ b) (hw : Reduced w)
    (hp : link S.X (S.T b e (dig b (p 2))) e w p) :
    S.D.Exact e w ∧ w.length ≤ S.X.C3 + dig b (p 2) := by
  let t := dig b (p 2)
  let u := S.T b e t
  have ht : 2 ≤ u := (S.size b e t).T2
  have hb' : (b:ℤ) ≤ u := (le_add_of_nonneg_right (by positivity : (0:ℤ) ≤ S.C)).trans (Tv_ge _ _ _ _ _)
  obtain ⟨-, -, hz,-,-,hw'⟩ := core_at S.good S.X (S.size b e t) e w hw _ _ _ hp.1 hp.2.1 hp.2.2
  have hlen : w.length ≤ S.X.C3 + t := by
    apply (pow_le_pow_iff_right₀ (by omega : 1 < u)).mp
    rw [pow_add]
    exact hw'.trans (mul_le_mul_of_nonneg_left ((lt_pow_dig hb hz).le.trans
      (pow_le_pow_left₀ (by positivity) hb' _)) (by positivity))
  refine ⟨?_,hlen⟩
  by_contra hn
  have hh := sol_nonexact_bound S.X S.lift hp.1 hp.2.1 hp.2.2 hn
  let v : ℤ := 1+e+(t:ℤ)^2
  have hv : 1 ≤ v := by unfold v; nlinarith [Int.natCast_nonneg e]
  have h1 : (1:ℤ)+e+w.length ≤ (1+S.X.C3)*v := by
    have h1 : (w.length:ℤ) ≤ S.X.C3 + t := by exact_mod_cast hlen
    have h2 : (S.X.C3:ℤ) ≤ S.X.C3*v := le_mul_of_one_le_right (by positivity) hv
    have h3 : (t:ℤ) ≤ (t:ℤ)^2 := by rcases Nat.eq_zero_or_pos t with h|h; simp [h]; exact le_self_pow₀ (by omega) (by decide)
    unfold v at *; nlinarith
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 S.r)
    (Int.natCast_nonneg S.c)
  rw [mul_pow,← mul_assoc] at h2
  have h3 : (S.c:ℤ)*(1+(S.X.C3:ℤ))^S.r ≤ S.C := by unfold C;push_cast;omega
  have h4 := mul_le_mul h3 (pow_le_pow_right₀ hv (Nat.le_succ S.r))
    (by positivity) (Int.natCast_nonneg _)
  have h5 : u ≤ (S.C:ℤ)*v^S.A := hh.trans (h2.trans h4)
  change (b:ℤ)+S.C*v^S.A ≤ _ at h5
  omega

lemma digit_info (hb : 2 ≤ b) (h : S.solves b e (dig b (p 2)) p) :
    ∃ w : Word, Reduced w ∧ link S.X (S.T b e (dig b (p 2))) e w p ∧
      S.D.Exact e w ∧ w.length ≤ S.X.C3 + dig b (p 2) := by
  obtain ⟨w,hw,hp⟩ := sol_word S.good S.X (S.size b e _) e (p 0) (p 1) (p 2) h
  exact ⟨w,hw,hp,S.lift_digit hb hw hp⟩

lemma digits {b : ℕ} (hb : 2 ≤ b) (e : ℕ) :
    W e ↔ ∃ p : Pt, S.solves b e (dig b (p 2)) p := by
  refine ⟨S.positive hb,?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨w,-,-,he,-⟩ := S.digit_info hb hp
  exact exact_W S.good e w he

end Setup

end
end SFB
