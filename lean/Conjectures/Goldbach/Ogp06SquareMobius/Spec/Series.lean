import Conjectures.Goldbach.Ogp06SquareMobius.Spec.Small

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Spec.Series.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open RamanujanPetersson
namespace OgpMobiusProof

/-! Positive power sums with a possible pole and a smaller error. -/
noncomputable section
namespace OGP.Spec
open RamanujanPetersson RamanujanPeterssonGeneral
variable {p : ℕ} [hp : Fact p.Prime] {w : ℕ} {A B : Multiset ℂ} {u v : ℕ → ℂ}

def ps (A : Multiset ℂ) (n : ℕ) := (A.map (·^n)).sum

theorem ps_plus (A B : Multiset ℂ) (n : ℕ) : ps (A+B) n = ps A n + ps B n := by
  simp [ps]

theorem ps_times (c : ℂ) (A : Multiset ℂ) (n : ℕ) :
    ps (A.map (c * ·)) n = c^n * ps A n := by
  induction A using Multiset.induction_on with
  | empty => simp [ps]
  | @cons x xs ih =>
    unfold ps at ih ⊢
    simp only [Multiset.map_cons,Multiset.sum_cons,mul_pow,mul_add,ih]

def Fits (p w : ℕ) (u : ℕ → ℂ) (A : Multiset ℂ) :=
  ∃ c : ℂ, Small (radius p w) (fun n => ps A n + 2 * u n - c * pole p w ^ n)

omit hp in
theorem Fits.change (h : Fits p w u A) (e : ∀ n, 0 < n → u n = v n) : Fits p w v A := by
  obtain ⟨c,b⟩ := h
  exact ⟨c,b.congr fun n hn => by rw [e n hn]⟩

omit hp in
theorem Fits.approx (h : Fits p w u A) (e : Small (radius p w) (fun n => v n - u n)) :
    Fits p w v A := by
  obtain ⟨c,b⟩ := h
  exact ⟨c,(b.add (e.mul 2)).congr fun _ _ => by ring⟩

theorem Fits.combine (h : Fits p (w+2) u A) (t : Fits p w v B) :
    Fits p (w+2) (fun n => u n + (p:ℂ)^n*v n) (A + B.map ((p:ℂ)*·)) := by
  obtain ⟨c,b⟩ := h
  obtain ⟨d,g⟩ := t
  have y := g.pow_mul (b:=(p:ℂ)) (by rw [Complex.norm_natCast]; exact_mod_cast hp.out.pos)
  rw [Complex.norm_natCast,← rad_two] at y
  refine ⟨c+d,(b.add y).congr fun n _ => ?_⟩
  rw [ps_plus,ps_times,pole_two,mul_pow]
  ring

variable (p M : ℕ) [Fact p.Prime]
def moment (d i n : ℕ) : ℂ :=
  (Geo.integral (GaloisField p n) M
    (fun t => t^d * symTrace i t (p^n:ℤ)):ℂ)
def raw (w n : ℕ) : ℂ := (Geo.integral (GaloisField p n) M (·^w):ℂ)

theorem raw_eq (w : ℕ) : raw p M w = moment p M w 0 := by
  funext n
  simp [raw,moment,symTrace]

theorem start (d : ℕ) : moment p M (d+1) 0 = moment p M d 1 := by
  funext n
  simp [moment,symTrace,pow_succ]

theorem step (d i n : ℕ) :
    moment p M (d+1) (i+1) n =
    moment p M d (i+2) n + (p:ℂ)^n * moment p M d i n := by
  simp only [moment,Geo.integral,Int.cast_sum,Int.cast_mul,Int.cast_pow,
    symTrace,Int.cast_sub,Int.cast_natCast,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

variable {p M : ℕ} [Fact p.Prime]
def Rows (p M : ℕ) [Fact p.Prime] := ∀ w, ∃ A, Fits p w (moment p M 0 w) A

theorem Rows.transfer (r : Rows p M) (d i : ℕ) {A : Multiset ℂ}
    (h : Fits p (d+i) (moment p M 0 (d+i)) A) :
    ∃ B, A ≤ B ∧ Fits p (d+i) (moment p M d i) B := by
  induction d generalizing i A with
  | zero =>
    rw [zero_add] at h ⊢
    exact ⟨A,le_rfl,h⟩
  | succ d ih =>
    cases i with
    | zero =>
      rw [Nat.add_zero,start] at *
      exact ih 1 h
    | succ i =>
      rw [show d+1+(i+1)=d+(i+2) by omega] at h ⊢
      obtain ⟨B,e,b⟩ := ih (i+2) h
      obtain ⟨U,u⟩ := r (d+i)
      obtain ⟨V,_,v⟩ := ih i u
      rw [show d+(i+2)=d+i+2 by omega] at b ⊢
      refine ⟨_,e.trans (Multiset.le_add_right _ _),(b.combine v).change ?_⟩
      exact fun n _ => (step p M d i n).symm

theorem Rows.raw_sum (r : Rows p M) (h : Fits p w (moment p M 0 w) A) :
    ∃ B, A ≤ B ∧ Fits p w (raw p M w) B := by
  rw [raw_eq]
  exact r.transfer w 0 h
end OGP.Spec
