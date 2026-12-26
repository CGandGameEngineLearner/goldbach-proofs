import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodTorsion

namespace SelOrder.Good
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
  {m q D : ℕ} {β : H}
variable {U : Type} [Group U] {f : U →* G K}

abbrev FixedTors (E : WeierstrassCurve K) (q : ℕ) (f : U →* G K) :=
  {P : B E // (∃ n : ℕ, q^n • P = 0) ∧ ∀ u : U, act E (f u) P = P}

def Generates (E : WeierstrassCurve K) (H : IntermediateField K (L K)) [Normal K H]
    (q k : ℕ) (f : U →* G K) (σ : G K) : Prop :=
  ∀ u : U, ∃ n : ℕ, res H (f u) = res H (σ^n) ∧
    ∀ P : B E, q^k • P = 0 → act E (f u) P = act E (σ^n) P

variable [E.IsElliptic]

lemma fixed_level (hf : Finite (FixedTors E q f)) :
    ∃ k : ℕ, ∀ x : FixedTors E q f, q^k • x.val = 0 := by
  choose n hn using fun x : FixedTors E q f => x.property.1
  obtain ⟨k,hk⟩ := Finite.bddAbove_range n
  exact ⟨k,fun x => up (hn x) (hk (Set.mem_range_self x))⟩

lemma pow_fixed (σ : G K) {P : B E} (hp : act E σ P = P) (n : ℕ) :
    act E (σ^n) P = P := by
  induction n with
  | zero => rw [pow_zero,act_one]
  | succ n ih => rw [pow_succ',act_mul,ih,hp]

set_option maxHeartbeats 1000000 in
lemma lang (hq : 2 ≤ q) (hf : Finite (FixedTors E q f)) {k : ℕ}
    (hk : ∀ x : FixedTors E q f, q^k • x.val = 0)
    {u : U} (hg : Generates E H q (k+1) f (f u))
    (z : B E) (hz : q • z = 0) :
    ∃ P : B E, q^(k+1) • P = 0 ∧ z = act E (f u) P - P := by
  let T := {x : B E // q • x = 0}
  let A := FixedTors E q f × T
  have ht : Finite T := (FieldDivisionGeometry K E q hq 0).1
  have ha : Finite A := inferInstanceAs (Finite (FixedTors E q f × T))
  have div (x : FixedTors E q f) : ∃ y : B E, q • y = x.val := by
    obtain ⟨_,hc⟩ := FieldDivisionGeometry K E q hq x.val
    have hq0 : 0 < q := by omega
    obtain ⟨⟨y,hy⟩⟩ := (Nat.card_pos_iff.mp (hc.trans_gt (by positivity))).1
    exact ⟨y,hy⟩
  choose b hb using div
  let p : A → B E := fun a => b a.1 + a.2.val
  have hp (a : A) : q • p a = a.1.val := by
    unfold p;rw [nsmul_add,hb,show q • a.2.val = 0 from a.2.property,add_zero]
  have hp' (a : A) : q^(k+1) • p a = 0 := by rw [pow_succ,mul_smul,hp,hk]
  have inj : Function.Injective p := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    have ee : x = x' := Subtype.ext (by
      change (x,y).1.val = (x',y').1.val
      rw [← hp (x,y),← hp (x',y'),e])
    subst x'
    exact Prod.ext rfl (Subtype.ext (add_left_cancel (show b x + y.val = b x + y'.val from e)))
  let g : A → T := fun a => ⟨act E (f u) (p a) - p a,by
    rw [nsmul_sub,← map_nsmul,hp,a.1.property.2 u,sub_self]⟩
  let o : FixedTors E q f := ⟨0,⟨0,by simp⟩,fun _ => map_zero _⟩
  have : Nonempty A := ⟨o,⟨z,hz⟩⟩
  let r : A → A := fun a => Function.invFun g (g a)
  have hr (a : A) : g (r a) = g a := Function.apply_invFun_apply
  let l : A → FixedTors E q f := fun a => ⟨p a - p (r a),by
    have hl : q^(k+1) • (p a - p (r a)) = 0 := by rw [nsmul_sub,hp',hp',sub_self]
    have hh : act E (f u) (p a - p (r a)) = p a - p (r a) := by
      rw [map_sub]
      have he : act E (f u) (p (r a)) - p (r a) = act E (f u) (p a) - p a :=
        congrArg Subtype.val (hr a)
      rw [sub_eq_iff_eq_add.mp he]
      abel
    refine ⟨⟨_,hl⟩,fun v => ?_⟩
    obtain ⟨n,_,hn⟩ := hg v
    rw [hn _ hl,pow_fixed _ hh]⟩
  let e : A → A := fun a => (l a,g a)
  have hi : Function.Injective e := by
    intro x y h
    have hg' : g x = g y := congrArg Prod.snd h
    have he : p x - p (r x) = p y - p (r y) := congrArg (fun a : A => a.1.val) h
    rw [show r x = r y from congrArg (Function.invFun g) hg'] at he
    exact inj (sub_left_inj.mp he)
  obtain ⟨a,he⟩ := Finite.surjective_of_injective hi (o,⟨z,hz⟩)
  exact ⟨p a,hp' a,congrArg (fun x : A => x.2.val) he.symm⟩


lemma power_coc {c : Cand E H q} (h : coc E c)
    {σ : G K} {P : B E} (he : rise E c σ = act E σ P - P) (n : ℕ) :
    rise E c (σ^n) = act E (σ^n) P - P := by
  induction n with
  | zero =>
    rw [pow_zero,act_one,sub_self]
    have hc := rise_coc E h 1 1
    rw [one_mul,act_one] at hc
    exact (add_left_cancel ((add_zero _).trans hc)).symm
  | succ n ih =>
    rw [pow_succ',rise_coc _ h,he,ih,map_sub,act_mul]
    abel

lemma all_lang (hq : 2 ≤ q) (hf : Finite (FixedTors E q f))
    (hg : ∀ n : ℕ, 0 < n → ∃ u : U, Generates E H q n f (f u))
    {c : Cand E H q} (h : coc E c) :
    ∃ P : B E, ∀ u : U, rise E c (f u) = act E (f u) P - P := by
  obtain ⟨k,hk⟩ := fixed_level hf
  obtain ⟨u,hu⟩ := hg (k+1) (Nat.succ_pos _)
  have hz : q • rise E c (f u) = 0 := by
    unfold rise
    rw [← map_nsmul,show q • (c (res H (f u))).val = 0 from (c _).property,map_zero]
  obtain ⟨P,hp,he⟩ := lang hq hf hk hu _ hz
  refine ⟨P,fun v => ?_⟩
  obtain ⟨n,hr,ha⟩ := hu v
  rw [ha _ hp,← power_coc h he]
  unfold rise;rw [hr]


end
end SelOrder.Good
