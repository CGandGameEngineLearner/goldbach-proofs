import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Tail

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap Polynomial
namespace Setup
variable {W : ℕ → Prop} (S : Setup W) {b e : ℕ} {t : ℤ} {w : Word} {p : Pt} {L : Tests}

def bound (b e : ℕ) (L : Tests) :=
  S.X.C3 + S.start b e L + small S.d S.s e (S.h b e L) (S.B b e L)
def limit (b e : ℕ) (L : Tests) (t : ℕ) :=
  S.h b e L + span (S.B b e L) (S.group b e L t)
def search (b e : ℕ) (L : Tests) :=
  (∃ w : Word, w.length ≤ S.bound b e L ∧ S.valid e (S.checkT e w) w) ∨
  ∃ t ∈ List.range (S.start b e L + modulus L), S.start b e L ≤ t ∧
    ∃ w : Word, w.length ≤ S.limit b e L t ∧ S.pass b e L t w

lemma eval_mod {x y M : ℤ} (h : x ≡ y [ZMOD M]) (p : ℤ[X]) : p.eval x ≡ p.eval y [ZMOD M] := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add,eval_add]; exact hp.add hq
  | monomial n a => rw [eval_monomial,eval_monomial];exact (Int.ModEq.refl _).mul (h.pow _)

lemma bounded {t : ℕ} (ht : S.start b e L ≤ t) (hw : S.pass b e L t w)
    (hex : S.D.Exact e w) : S.search b e L := by
  let m := modulus L
  let a := S.start b e L
  let z := a+(t-a) % m
  have hz : S.start b e L ≤ z := Nat.le_add_right _ _
  have hz' : z < a+m := Nat.add_lt_add_left (Nat.mod_lt _ (modulus_pos _)) _
  have htz : (t:ℤ) ≡ z [ZMOD m] := by
    have hh : t ≡ z [MOD m] := by
      change t % m = (a + (t-a) % m) % m
      rw [Nat.add_mod_mod,Nat.add_sub_of_le ht]
    exact_mod_cast hh
  have hpz : S.pass b e L z w := by
    obtain ⟨hr,hu,hp,hq⟩ := hw
    obtain ⟨f,hf⟩ := S.exact_at hex
    have hev : S.T b e t ≡ S.T b e z [ZMOD m] :=
      (Int.ModEq.refl _).add ((Int.ModEq.refl _).mul (((Int.ModEq.refl _).add (htz.pow 2)).pow _))
    refine ⟨hr,hu,?_,?_⟩
    · unfold valid; rw [(hf _).eq (S.size b e z)];exact hf _
    · rw [(hf _).eq (S.size b e z)]
      rw [(hf _).eq (S.size b e t)] at hq
      obtain ⟨i,u,v,rfl,ha,hv⟩ := tall_cut hu
      exact S.via ht hz ha hv hv hr hr (hf _) (hf _) htz (fun j => eval_mod hev (f j)) hq
  obtain ⟨v,c,hv,-,hl,-⟩ := S.restore hz hpz []
  exact Or.inr ⟨z,List.mem_range.mpr hz',hz,v,by simpa [limit] using hl,hv⟩

lemma find (hb : 2 ≤ b) (hp : S.ok b e L (dig b (p 2)) p) : S.search b e L := by
  let t := dig b (p 2)
  obtain ⟨w,hr,hl,he,hn⟩ := S.digit_info hb hp.1
  by_cases ht : S.start b e L ≤ t
  · by_cases hu : Tall (S.B b e L) (w.drop (S.h b e L))
    · apply S.bounded ht _ he
      refine ⟨hr,hu,?_,?_⟩
      · unfold valid; rw [hl.eq (S.size _ _ _)]; exact hl
      · rw [hl.eq (S.size _ _ _)];exact hp.2
    obtain ⟨v,hv,hv'⟩ := exceptional S.shrink hr he hu
    exact Or.inl ⟨v,by unfold bound;omega,S.exact_check.mpr hv'⟩
  exact Or.inl ⟨w,by unfold bound;unfold t at ht;omega,S.exact_check.mpr he⟩

lemma decide_iff (hb : 2 ≤ b) (hpos : W e → ∃ p : Pt, S.ok b e L (dig b (p 2)) p)
    (hneg : ¬ W e → ∀ t, sparse (S.ok b e L t)) : W e ↔ S.search b e L := by
  refine ⟨fun hw => (hpos hw).elim fun _ hp => S.find hb hp,?_⟩
  rintro (⟨w,-,hw⟩|⟨t,-,ht,w,-,hw⟩)
  · exact exact_W S.good e w (S.exact_check.mp hw)
  by_contra h
  exact S.pass_lower ht hw (hneg h t)

end Setup

end
end SFB

