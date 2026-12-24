import Mathlib

namespace ModelMove
noncomputable section
open MvPolynomial
open scoped ENat
abbrev L := List (ℤ × ℕ × ℕ)
abbrev M := L × L × L
abbrev K := AlgebraicClosure ℚ
abbrev R := MvPolynomial (Fin 2) K
def poly (l : L) : MvPolynomial (Fin 2) ℤ :=
  (l.map fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2).sum
def ev {F : Type} [Field F] (l : L) (x : F × F) := aeval ![x.1,x.2] (poly l)
def Z (l : L) := {u : ℚ × ℚ | ev l u = 0}
def U {F : Type} [Field F] (l : L) (p : M) := {u : F × F | ev l u = 0 ∧ ev p.1 u ≠ 0}
def act {F : Type} [Field F] (p : M) (u : F × F) := (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u)
def liftQ (u : ℚ × ℚ) : K × K := (algebraMap ℚ K u.1,algebraMap ℚ K u.2)
def extK (l : L) : R := MvPolynomial.map (Int.castRingHom K) (poly l)
def exceptional (l : L) (p : M) := Z l ∩ Z p.1

lemma ev_extK (l : L) (u : K × K) :
    eval ![u.1,u.2] (extK l) = ev l u := by
  rw [extK,eval_map]
  rfl

lemma lift_ev (l : L) (u : ℚ × ℚ) :
    algebraMap ℚ K (ev l u) = ev l (liftQ u) := by
  unfold ev
  rw [aeval_def,aeval_def,eval₂_comp_left]
  congr 1
  · funext i
    fin_cases i <;> rfl

lemma lift_inj : Function.Injective liftQ := by
  intro u v h
  exact Prod.ext ((algebraMap ℚ K).injective (congrArg Prod.fst h))
    ((algebraMap ℚ K).injective (congrArg Prod.snd h))

lemma lift_act (p : M) (u : ℚ × ℚ) : liftQ (act p u) = act p (liftQ u) := by
  simp only [liftQ,act,map_div₀,lift_ev]

lemma lift_U (l : L) (p : M) (u : ℚ × ℚ) : liftQ u ∈ U l p ↔ u ∈ U l p := by
  simp only [U,Set.mem_ofPred_eq,ne_eq,← lift_ev,map_eq_zero_iff _ (algebraMap ℚ K).injective]

set_option maxHeartbeats 1700000 in
lemma minimal_pair {f g : R} (hf : Irreducible f) (hg : ¬ f ∣ g)
    (J : Ideal R) [J.IsPrime] (hx : f ∈ J) (hy : g ∈ J) :
    J ∈ (Ideal.span {f,g}).minimalPrimes := by
  have hfg : Ideal.span {f,g} ≤ J := Ideal.span_le.mpr (by
    intro x hx'
    rcases Set.mem_insert_iff.mp hx' with rfl|h
    · exact hx
    · rw [Set.mem_singleton_iff.mp h];exact hy)
  obtain ⟨Q,hQ,e⟩ := Ideal.exists_minimalPrimes_le hfg
  have he : Q = J := by
    by_contra hn
    have : Q.IsPrime := hQ.isPrime
    have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
    have hf' : (⊥ : Ideal R) < Ideal.span {f} :=
      bot_lt_iff_ne_bot.mpr (mt Ideal.span_singleton_eq_bot.mp hf.ne_zero)
    have hg' : Ideal.span {f} < Q := by
      refine lt_of_le_not_ge ?_ fun h => hg (Ideal.mem_span_singleton.mp (h
        (hQ.le (Ideal.subset_span (by simp : g ∈ ({f,g} : Set R))))))
      exact (Ideal.span_mono (by simp : ({f} : Set R) ⊆ {f,g})).trans hQ.le
    have b : (3 : ℕ∞) ≤ J.height := by
      refine le_trans ?_ (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne e hn))
      refine le_trans ?_ (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime hg') 1)
      refine le_trans ?_ (add_le_add_left (add_le_add_left
        (Ideal.height_add_one_le_of_lt_of_isPrime hf') 1) 1)
      exact le_trans (by norm_num : (3 : ℕ∞) ≤ 0+1+1+1)
        (by gcongr;exact bot_le)
    have hb := (WithBot.coe_le_coe.mpr b).trans (Ideal.height_le_ringKrullDim_of_isPrime (I:=J))
    have hd : ringKrullDim R = ↑(2 : ℕ∞) := by simp [R]
    have hh : (3 : ℕ∞) ≤ 2 := WithBot.coe_le_coe.mp (hb.trans_eq hd)
    norm_num at hh
  exact he ▸ hQ

def atPoint (u : K × K) := RingHom.ker (eval ![u.1,u.2] : R →+* K)

lemma atPoint_inj : Function.Injective atPoint := by
  intro u v h
  have hh (i : Fin 2) : ![v.1,v.2] i = ![u.1,u.2] i := by
    have h₁ : (X i - C (![u.1,u.2] i) : R) ∈ atPoint u := by
      simp [atPoint,RingHom.mem_ker]
    rw [h] at h₁
    simpa [atPoint,RingHom.mem_ker,sub_eq_zero] using h₁
  exact Prod.ext (hh 0).symm (hh 1).symm

lemma exc_fin {l : L} {p : M} (hl : Irreducible (extK l)) (hu : (U (F:=K) l p).Nonempty) :
    (exceptional l p).Finite := by
  obtain ⟨u,hu,hu'⟩ := hu
  have hg : ¬ extK l ∣ extK p.1 := by
    rintro ⟨h,e⟩
    apply hu'
    rw [← ev_extK,e,map_mul,ev_extK,hu,zero_mul]
  refine Set.Finite.of_injOn (f:=atPoint ∘ liftQ) ?_ (atPoint_inj.comp lift_inj).injOn
    (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {extK l,extK p.1}))
  rintro x ⟨(hx : ev l x = 0),(hy : ev p.1 x = 0)⟩
  simp only [Function.comp_apply,atPoint]
  have : (RingHom.ker (eval ![(liftQ x).1,(liftQ x).2] : R →+* K)).IsPrime := RingHom.ker_isPrime _
  apply minimal_pair hl hg
  · rw [RingHom.mem_ker,ev_extK,←lift_ev,hx,map_zero]
  · rw [RingHom.mem_ker,ev_extK,←lift_ev,hy,map_zero]

def good (l w : L) (p q : M) : Prop :=
  ∀ x ∈ U (F:=K) l p, act p x ∈ U w q ∧ act q (act p x) = x

lemma descend {l w : L} {p q : M} (h : good l w p q) (u : ℚ × ℚ) (hu : u ∈ U l p) :
    act p u ∈ U w q ∧ act q (act p u) = u := by
  obtain ⟨hm,he⟩ := h (liftQ u) ((lift_U l p u).mpr hu)
  refine ⟨(lift_U w q _).mp ?_,lift_inj ?_⟩
  · rw [lift_act]
    exact hm
  · rw [lift_act,lift_act]
    exact he

def openIso {l w : L} {p q : M} (h : good l w p q) (h' : good w l q p) :
    ↥(U (F:=ℚ) l p) ≃ ↥(U (F:=ℚ) w q) where
  toFun u := ⟨act p u, (descend h _ u.property).1⟩
  invFun u := ⟨act q u, (descend h' _ u.property).1⟩
  left_inv u := Subtype.ext (descend h _ u.property).2
  right_inv u := Subtype.ext (descend h' _ u.property).2

lemma cut_eq (l : L) (p : M) :
    Z l = U (F:=ℚ) l p ∪ exceptional l p := by
  ext x
  simp only [U,exceptional,Z,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq,ne_eq]
  tauto

lemma infinite_open {l : L} {p : M} (hf : (exceptional l p).Finite) :
    (Z l).Infinite ↔ (U (F:=ℚ) l p).Infinite := by
  rw [cut_eq l p,Set.infinite_union]
  exact or_iff_left (fun h => h hf)

lemma cut_disjoint (l : L) (p : M) : Disjoint (U (F:=ℚ) l p) (exceptional l p) :=
  Set.disjoint_left.mpr fun _ h h' => h.2 h'.2

lemma transport {l w : L} {p q : M} (hl : Irreducible (extK l)) (hw : Irreducible (extK w))
    (ha : (U (F:=K) l p).Nonempty) (hb : (U (F:=K) w q).Nonempty)
    (h : good l w p q) (h' : good w l q p) :
    ((Z l).Infinite ↔ (Z w).Infinite) ∧ ∀ B : List (ℚ × ℚ),
      ((∀ u ∈ B, u ∈ exceptional l p) ∧
        {u | u ∈ exceptional l p ∧ u ∉ B}.ncard = (exceptional w q).ncard) →
      Nonempty (Z w ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u ∉ B}) := by
  classical
  have hf := exc_fin hl ha
  have hg := exc_fin hw hb
  let e := openIso h h'
  constructor
  · rw [infinite_open hf,infinite_open hg]
    exact not_congr e.finite_iff
  intro B hB
  let Y := {u | u ∈ exceptional l p ∧ u ∉ B}
  have hy : Y ⊆ exceptional l p := fun _ hu => hu.1
  have hhY : Finite Y := hf.subset hy
  have hhW : Finite (exceptional w q) := hg
  obtain ⟨f⟩ : Nonempty (↥(exceptional w q) ≃ ↥Y) := Finite.card_eq.mp (by
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact hB.2.symm)
  have eB : {u : ℚ × ℚ | u ∈ Z l ∧ u ∉ B} = U (F:=ℚ) l p ∪ Y := by
    ext u
    constructor
    · rintro ⟨hu,hn⟩
      rw [cut_eq l p] at hu
      exact hu.imp_right (fun ht => ⟨ht,hn⟩)
    · rintro (hu|hu)
      · exact ⟨hu.1, fun hmem => (Set.disjoint_left.mp (cut_disjoint l p)) hu (hB.1 _ hmem)⟩
      · exact ⟨hu.1.1,hu.2⟩
  rw [eB,cut_eq w q]
  exact ⟨(Equiv.Set.union (cut_disjoint w q)).trans
    ((Equiv.sumCongr e.symm f).trans (Equiv.Set.union ((cut_disjoint l p).mono_right hy)).symm)⟩

end
end ModelMove

theorem Conjectures.CenterManuscripts.ModelRationalTransport : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; ∀ l w p q, absq l → absq w → iso l w p q → (((Z l).Infinite ↔ (Z w).Infinite) ∧ ∀ B, balanced l w p q B → Nonempty (Z w ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u ∉ B}))) := by
  intro poly Z absq high K par one bad M ev U act iso X balanced l w p q hl hw h
  exact ModelMove.transport (l:=l) (w:=w) (p:=p) (q:=q) hl hw h.1 h.2.1 h.2.2.1 h.2.2.2
