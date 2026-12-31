import Mathlib

/-
Adapted from the public BridgeReductiveOrbitDescent proof by allezgavin
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/07c9bdc417788d6df378a52d1d61eb20c678cb4e
Source directory lean/Conjectures/LanglandsBridges/BridgeReductiveOrbitDescent
The changes combine the source modules in dependency order, close their file scopes
and rename the final declaration ODesc.descent. Original credits are preserved.
Licensed under the Apache License, Version 2.0 (the “License”).
The full license is included in this repository's LICENSE file:
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/07c9bdc417788d6df378a52d1d61eb20c678cb4e/LICENSE
You may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Source file Defs.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ : Type} [Field k] [Fintype σ] [DecidableEq σ]

def pd (p : MvPolynomial σ k) (x v : σ → k) : k :=
  ∑ i, eval x (pderiv i p) * v i

def Van (S : Set (σ → k)) (p : MvPolynomial σ k) := ∀ x ∈ S, eval x p = 0

def Zcl (S : Set (σ → k)) (x : σ → k) := ∀ p, Van S p → eval x p = 0

def Tang (S : Set (σ → k)) (x v : σ → k) := ∀ p, Van S p → pd p x v = 0

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev IX (n : ℕ) := Fin n × Fin n
abbrev TX (n m : ℕ) := Fin m × Fin n × Fin n
variable {n m : ℕ}
def mat (A : Mat k n) (i : IX n) := A i.1 i.2
def tup (A : Fin m → Mat k n) (i : TX n m) := A i.1 i.2.1 i.2.2
def conjT (g : (Mat k n)ˣ) (A : Fin m → Mat k n) (i : Fin m) :=
  g.val * A i * (↑(g⁻¹) : Mat k n)
def orb (H : Subgroup (Mat k n)ˣ) (A : Fin m → Mat k n) : Set (TX n m → k) :=
  Set.range fun g : H => tup (conjT g.val A)

def pts (H : Subgroup (Mat k n)ˣ) : Set (IX n → k) :=
  Set.range fun g : H => mat g.val.val

def alg (H : Subgroup (Mat k n)ˣ) : Submodule k (Mat k n) :=
  ⟨⟨⟨{X | Tang (pts H) (mat 1) (mat X)}, by
    intro X Y h g p hp
    have h1 : pd p (mat 1) (mat X) = 0 := h p hp
    have h2 : pd p (mat 1) (mat Y) = 0 := g p hp
    unfold pd at *
    simpa [mat, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) h1 h2⟩, by intro p _; simp [pd, mat]⟩, by
    intro a X h p hp
    have h1 : pd p (mat 1) (mat X) = 0 := h p hp
    unfold pd at *
    simpa [mat, Finset.mul_sum, mul_left_comm, mul_assoc] using congrArg (a * ·) h1⟩
end ODesc
end

-- Source file Principal.lean by allezgavin, combined as described above.
/- Adapted from @lucifer-st's verified BridgeTupleOrbitPrincipalOpen, commit 1755afb546.
   The tuple is arbitrary here and only the acting subgroup needs defining equations. -/

private theorem openSetTuple : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i) * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    ∀ K : Subgroup Mˣ,
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
      ∃ f, ev (conj 1) f ≠ 0 ∧ ∀ B, cl K B → ev B f ≠ 0 → ∃ g : K, conj g.val = B) := by
  classical
  intro k _ _ _ n m M val A conj ev cl K hK
  let σ := Bool × Fin n × Fin n
  let τ := Fin m × Fin n × Fin n
  let P := MvPolynomial τ k
  let Q := MvPolynomial σ k
  let X := fun (g : Mˣ) (i : σ) => (if i.1 then g else g⁻¹).val i.2.1 i.2.2
  let L (z : σ → k) (b : Bool) : M := Matrix.of fun i j => z (b,i,j)
  let D (z : σ → k) (i : Fin m) := L z true * (A i) * L z false
  let co (B : Fin m → M) (i : τ) := B i.1 i.2.1 i.2.2
  let pt (B : Fin m → M) : PrimeSpectrum P :=
    ⟨RingHom.ker (MvPolynomial.eval (co B)), RingHom.ker_isPrime _⟩
  have pm (B : Fin m → M) (f : P) : f ∈ (pt B).asIdeal ↔ ev B f = 0 := Iff.rfl
  have DX (g : Mˣ) : D (X g) = conj g := rfl
  let Z : Set Q := {p | ∀ g : K, MvPolynomial.eval (X g.val) p = 0}
  let t : P →ₐ[k] Q := MvPolynomial.aeval (fun i : τ =>
    ∑ l : Fin n, (∑ j : Fin n,
      (MvPolynomial.X (true,i.2.1,j) : Q) * MvPolynomial.C ((A i.1) j l)) *
        MvPolynomial.X (false,l,i.2.2))
  have ht (z : σ → k) (p : P) : MvPolynomial.eval z (t p) = ev (D z) p := by
    have h : (MvPolynomial.aeval (R := k) z).comp t = MvPolynomial.aeval (co (D z)) := by
      ext i
      simp [t,co,D,L,map_sum]
      rfl
    exact DFunLike.congr_fun h p
  let T := PrimeSpectrum.comap t.toRingHom '' PrimeSpectrum.zeroLocus Z
  have con : Topology.IsConstructible T := by
    have fp : t.toRingHom.FinitePresentation := by
      apply RingHom.FinitePresentation.of_finiteType.mp
      apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k P)
      have he : t.toRingHom.comp (algebraMap k P) = algebraMap k Q :=
        RingHom.ext (fun x => t.commutes x)
      rw [he]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact PrimeSpectrum.isConstructible_comap_image fp
      ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
        (PrimeSpectrum.isClosed_zeroLocus Z).isOpen_compl).of_compl
  have inside (g : K) : pt (conj g.val) ∈ T := by
    let y : PrimeSpectrum Q := ⟨RingHom.ker (MvPolynomial.eval (X g.val)), RingHom.ker_isPrime _⟩
    refine ⟨y,fun p hp => hp g,?_⟩
    apply PrimeSpectrum.ext
    ext p
    change MvPolynomial.eval (X g.val) (t p) = 0 ↔ ev (conj g.val) p = 0
    rw [ht,DX]
  have lift (B : Fin m → M) (hb : pt B ∈ T) : ∃ g : K, conj g.val = B := by
    obtain ⟨p,hp,hpb⟩ := hb
    obtain ⟨q,hq,hpq⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    obtain ⟨z,hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hq
    have van (f : Q) (hf : f ∈ p.asIdeal) : MvPolynomial.eval z f = 0 := by
      have hm := hpq hf
      rw [hz,MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
      exact hm
    have zero (f : Q) (hf : ∀ g : K, MvPolynomial.eval (X g.val) f = 0) :
        MvPolynomial.eval z f = 0 := van f (hp hf)
    have inv (b : Bool) : L z b * L z (!b) = 1 := by
      ext i j
      let f : Q := (∑ l : Fin n, MvPolynomial.X (b,i,l) * MvPolynomial.X (!b,l,j)) -
        MvPolynomial.C ((1 : M) i j)
      have calc' (w : σ → k) : MvPolynomial.eval w f = (L w b * L w (!b)) i j - (1 : M) i j := by
        simp [f,L]
        rfl
      apply sub_eq_zero.mp
      rw [← calc']
      apply zero
      intro g
      rw [calc']
      cases b
      · change ((g.val⁻¹).val * g.val.val) i j - _ = _
        rw [Units.inv_mul,sub_self]
      · change (g.val.val * (g.val⁻¹).val) i j - _ = _
        rw [Units.mul_inv,sub_self]
    let g : Mˣ := ⟨L z true,L z false,inv true,inv false⟩
    have hkg : g ∈ K := by
      apply hK
      intro f hf
      let r := MvPolynomial.rename (R := k) (fun i : Fin n × Fin n => (true,i.1,i.2) : Fin n × Fin n → σ)
      have e (w : σ → k) : MvPolynomial.eval w (r f) =
          MvPolynomial.eval (fun i : Fin n × Fin n => w (true,i.1,i.2)) f := by
        simp [r,MvPolynomial.eval_rename]
        rfl
      change MvPolynomial.eval (fun i : Fin n × Fin n => z (true,i.1,i.2)) f = 0
      rw [← e]
      apply zero
      intro u
      rw [e]
      exact hf u
    refine ⟨⟨g,hkg⟩,?_⟩
    change D z = B
    funext i
    ext l j
    let f : P := MvPolynomial.X (i,l,j) - MvPolynomial.C (B i l j)
    have hf : f ∈ (PrimeSpectrum.comap t.toRingHom p).asIdeal := by
      rw [hpb,pm]
      simp [f,ev]
    have h := van (t f) hf
    rw [ht] at h
    simpa [ev,f,sub_eq_zero] using h
  have evmul (B) (x y : P) : ev B (x*y) = ev B x * ev B y := map_mul (MvPolynomial.eval (co B)) x y
  let good := fun (s : Set (PrimeSpectrum P)) => ∀ f : P, (∃ g : K, ev (conj g.val) f ≠ 0) →
    ∃ h : P, (∃ g : K, ev (conj g.val) h ≠ 0) ∧
    (∀ B : Fin m → M, ev B h ≠ 0 → ev B f ≠ 0) ∧
    ∀ B C : Fin m → M, cl K B → cl K C → ev B h ≠ 0 → ev C h ≠ 0 →
      (pt B ∈ s ↔ pt C ∈ s)
  have goodAll (S : Set (PrimeSpectrum P)) (hcS : Topology.IsConstructible S) : good S := by
    induction hcS using Topology.IsConstructible.empty_union_induction with
    | open_retrocompact s ho _ =>
      intro f hf
      by_cases hh : ∃ B, cl K B ∧ ev B f ≠ 0 ∧ pt B ∈ s
      · obtain ⟨B,hb,hf',hb'⟩ := hh
        obtain ⟨_,⟨p,rfl⟩,hp,hs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp ho (pt B) hb'
        have hpos : ev B p ≠ 0 := hp
        refine ⟨f*p,?_,fun C h => left_ne_zero_of_mul (by rw [← evmul];exact h),?_⟩
        · by_contra! h
          exact (mul_ne_zero hf' hpos) ((evmul B f p).symm.trans (hb _ h))
        · intro C D _ _ hc hd
          exact iff_of_true (hs (show ev C p ≠ 0 from right_ne_zero_of_mul
            (by rw [← evmul];exact hc))) (hs (show ev D p ≠ 0 from right_ne_zero_of_mul
            (by rw [← evmul];exact hd)))
      · exact ⟨f,hf,fun _ h => h,fun B C hb hc hB hC =>
          iff_of_false (fun h => hh ⟨B,hb,hB,h⟩) (fun h => hh ⟨C,hc,hC,h⟩)⟩
    | union s _ u _ ih jh =>
      intro f hf
      obtain ⟨g,hg,sg,sb⟩ := ih f hf
      obtain ⟨h,hg',tg,tb⟩ := jh g hg
      refine ⟨h,hg',fun B hb => sg B (tg B hb),?_⟩
      intro B C hb hc hB hC
      exact or_congr (sb B C hb hc (tg B hB) (tg C hC)) (tb B C hb hc hB hC)
    | compl s _ ih =>
      intro f hf
      obtain ⟨g,hg,sg,sb⟩ := ih f hf
      exact ⟨g,hg,sg,fun B C hb hc hB hC => not_congr (sb B C hb hc hB hC)⟩
  obtain ⟨f,⟨g,hg⟩,_,he⟩ := goodAll T con 1 ⟨1,by simp [ev]⟩
  have goodf (B) (hb : cl K B) (hf : ev B f ≠ 0) : ∃ u : K, conj u.val = B :=
    lift B ((he _ _ hb (fun _ h => h g) hf hg).mpr (inside g))
  let act (B : Fin m → M) := fun i => g.val.val * B i * (g.val⁻¹).val
  let subst : P →ₐ[k] P := MvPolynomial.aeval (fun i : τ =>
    ∑ l : Fin n, (∑ j : Fin n, MvPolynomial.C (g.val.val i.2.1 j) *
      (MvPolynomial.X (i.1,j,l) : P)) * MvPolynomial.C ((g.val⁻¹).val l i.2.2))
  have hs (B : Fin m → M) (p : P) : ev B (subst p) = ev (act B) p := by
    have h : (MvPolynomial.aeval (R := k) (co B)).comp subst = MvPolynomial.aeval (co (act B)) := by
      ext i
      simp [subst,co,act,map_sum]
      rfl
    exact DFunLike.congr_fun h p
  have ac (u : Mˣ) : act (conj u) = conj (g.val * u) := by
    funext i
    simp [act,conj,mul_assoc]
  refine ⟨subst f,by rw [hs,ac,mul_one]; exact hg,?_⟩
  intro B hb hn
  have hc : cl K (act B) := by
    intro p hp
    rw [← hs]
    apply hb
    intro u
    rw [hs,ac]
    exact hp (g*u)
  rw [hs] at hn
  obtain ⟨u,hu⟩ := goodf _ hc hn
  refine ⟨g⁻¹*u,?_⟩
  apply_fun act
  · rw [ac,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel_left,hu]
  · intro Y Z eq
    funext i
    have h := congrArg (fun B : Fin m → M => (g.val⁻¹).val * B i * g.val.val) eq
    simpa [act,mul_assoc,← mul_assoc (g.val⁻¹).val g.val.val] using h

namespace ODesc
open MvPolynomial
theorem principal {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ) {m : ℕ}
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (A : Fin m → Mat k n) :
    ∃ p : MvPolynomial (TX n m) k, eval (tup A) p ≠ 0 ∧
      ∀ B : Fin m → Mat k n, Zcl (orb H A) (tup B) → eval (tup B) p ≠ 0 → tup B ∈ orb H A := by
  obtain ⟨p, hp, h⟩ := openSetTuple k n m A H (by
    intro g hg
    apply hc
    intro p hp
    apply hg
    intro u
    exact hp _ ⟨u,rfl⟩)
  refine ⟨p, ?_, ?_⟩
  · change eval (fun t : TX n m => A t.1 t.2.1 t.2.2) p ≠ 0
    simpa using hp
  intro B hb hne
  obtain ⟨g, rfl⟩ := h B (by
    intro f hf
    apply hb f
    rintro _ ⟨u,rfl⟩
    exact hf u) hne
  exact ⟨g,rfl⟩
end ODesc

-- Source file PD.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ : Type} [Field k] [Fintype σ] {n : ℕ}

def D (w : σ → MvPolynomial σ k) : Module.End k (MvPolynomial σ k) :=
    { toFun := fun p => ∑ i, pderiv i p * w i
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }

theorem D_C (w : σ → MvPolynomial σ k) (a : k) : D w (C a) = 0 := by simp [D]

theorem D_X (w : σ → MvPolynomial σ k) (i : σ) : D w (X i) = w i := by classical simp [D, pderiv_X, Pi.single_apply]

theorem D_mul (w : σ → MvPolynomial σ k) (p q : MvPolynomial σ k) : D w (p*q) = D w p*q + p*D w q := by
  simp [D, Derivation.leibniz, Finset.sum_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  ring_nf

theorem eval_D (w : σ → MvPolynomial σ k) (p : MvPolynomial σ k) (x : σ → k) : eval x (D w p) = pd p x (fun i => eval x (w i)) := by simp [D, pd]

theorem pd_C (a : k) (x v : σ → k) : pd (C a) x v = 0 := by simp [pd]

theorem pd_X (i : σ) (x v : σ → k) : pd (X i) x v = v i := by classical simp [pd, pderiv_X, Pi.single_apply]

theorem pd_add (p q : MvPolynomial σ k) (x v : σ → k) : pd (p+q) x v = pd p x v + pd q x v := by simp [pd, add_mul, Finset.sum_add_distrib]

theorem pd_mul (p q : MvPolynomial σ k) (x v : σ → k) : pd (p*q) x v = pd p x v * eval x q + eval x p * pd q x v := by
  simp [pd, Derivation.leibniz, Finset.sum_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  ring_nf

end ODesc
end

-- Source file DX.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] [Fintype σ] [Fintype τ] {n m : ℕ}

theorem chain (w : σ → MvPolynomial τ k) (p : MvPolynomial σ k) (x v : τ → k) :
    pd (bind₁ w p) x v = pd p (fun i => eval x (w i)) (fun i => pd (w i) x v) := by
  have he (q : MvPolynomial σ k) : eval x (bind₁ w q) = eval (fun i => eval x (w i)) q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q h g => simp [h, g]
    | mul_X p i h => simp [h]
  induction p using MvPolynomial.induction_on with
  | C a => simp [pd_C]
  | add p q h g => simp [pd_add, h, g]
  | mul_X p i h => rw [map_mul, pd_mul, pd_mul, h, he, he, bind₁_X_right, pd_X]

theorem pd_sum {ι : Type} (s : Finset ι) (w : ι → MvPolynomial σ k) (x v : σ → k) :
    pd (∑ i ∈ s, w i) x v = ∑ i ∈ s, pd (w i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pd]
  | insert a s h ih => rw [Finset.sum_insert h, pd_add, ih, Finset.sum_insert h]

theorem trans {S : Set (τ → k)} {T : Set (σ → k)} {x v : τ → k}
    (w : σ → MvPolynomial τ k)
    (hs : ∀ y ∈ S, (fun i => eval y (w i)) ∈ T) (ht : Tang S x v) :
    Tang T (fun i => eval x (w i)) (fun i => pd (w i) x v) := by
  intro p hp
  rw [← chain]
  apply ht
  intro y hy
  have he : eval y (bind₁ w p) = eval (fun i => eval y (w i)) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q h g => simp [h, g]
    | mul_X p i h => simp [h]
  exact he.trans (hp _ (hs _ hy))

def DX (A : Mat k n) : Module.End k (MvPolynomial (IX n) k) := D fun i => ∑ j, X (i.1,j) * C (A j i.2)

theorem DX_C (A : Mat k n) (a : k) : DX A (C a) = 0 := D_C _ _

theorem DX_X (A : Mat k n) (i : IX n) : DX A (X i) = ∑ j, X (i.1,j) * C (A j i.2) := D_X _ _

theorem DX_mul (A : Mat k n) (p q : MvPolynomial (IX n) k) : DX A (p*q) = DX A p*q + p*DX A q := D_mul _ _ _

theorem eval_DX (A : Mat k n) (p : MvPolynomial (IX n) k) (g : Mat k n) : eval (mat g) (DX A p) = pd p (mat g) (mat (g*A)) := by
  unfold DX
  rw [eval_D]
  simp [mat]
  rfl

theorem leftTan {H : Subgroup (Mat k n)ˣ} {A : Mat k n} (h : A ∈ alg H) (g : H) :
    Tang (pts H) (mat g.val.val) (mat (g.val.val*A)) := by
  let w : IX n → MvPolynomial (IX n) k := fun i => ∑ j, C (g.val.val i.1 j) * X (j,i.2)
  have he (M : Mat k n) : (fun i => eval (mat M) (w i)) = mat (g.val.val*M) := by
    funext i
    simp [w, mat, Matrix.mul_apply]
  have ht := trans (S := pts H) (T := pts H) (x := mat 1) (v := mat A) w
    (by rintro _ ⟨u,rfl⟩; exact ⟨g*u,(he _).symm⟩) h
  have hd : (fun i => pd (w i) (mat 1) (mat A)) = mat (g.val.val*A) := by
    funext i
    simp [w, pd_sum, pd_mul, pd_C, pd_X, mat, Matrix.mul_apply]
  rwa [he, mul_one, hd] at ht

theorem DX_Van {H : Subgroup (Mat k n)ˣ} {A : Mat k n} (h : A ∈ alg H) (p : MvPolynomial (IX n) k) (hp : Van (pts H) p) : Van (pts H) (DX A p) := by
  rintro _ ⟨g,rfl⟩
  rw [eval_DX]
  exact leftTan h g p hp

end ODesc
end

-- Source file Stable.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] [Fintype σ] [Fintype τ] {n m : ℕ}

private theorem double_X (A B : Mat k n) (i : IX n) :
    eval (mat 1) (DX A (DX B (X i))) = (A*B) i.1 i.2 := by
  rw [DX_X, map_sum, map_sum]
  simp [DX_mul, DX_C, eval_DX, pd_X, mat, Matrix.mul_apply]

private theorem bracketAux (A B : Mat k n) (p : MvPolynomial (IX n) k) :
    eval (mat 1) (DX A (DX B p)) - eval (mat 1) (DX B (DX A p)) =
      eval (mat 1) (DX (A*B-B*A) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [DX_C]
  | add p q hp hq =>
    simp only [map_add]
    rw [← hp, ← hq]
    ring
  | mul_X p i h =>
    simp only [DX_mul, map_add, map_mul, double_X]
    rw [← h]
    have h1 (Y : Mat k n) : eval (mat 1) (DX Y (X i)) = Y i.1 i.2 := by
      rw [eval_DX, pd_X, one_mul]
      rfl
    simp only [h1, Matrix.sub_apply]
    ring

theorem bracket (H : Subgroup (Mat k n)ˣ) (A : Mat k n) (ha : A ∈ alg H)
    (B : Mat k n) (hb : B ∈ alg H) : A*B - B*A ∈ alg H := by
  intro p hp
  have h1 : mat (1 : Mat k n) ∈ pts H := ⟨1, rfl⟩
  have h := bracketAux A B p
  rw [DX_Van ha _ (DX_Van hb _ hp) _ h1, DX_Van hb _ (DX_Van ha _ hp) _ h1,
    sub_zero, eval_DX, one_mul] at h
  exact h.symm

def mpoly (l r : Mat k n) (i : IX n) : MvPolynomial (IX n) k :=
  ∑ z, (∑ y, C (l i.1 y) * X (y,z)) * C (r z i.2)

theorem emat (l r x : Mat k n) :
    (fun i => eval (mat x) (mpoly l r i)) = mat (l*x*r) := by
  funext i
  simp [mpoly, mat, Matrix.mul_apply]

theorem dmat (l r x v : Mat k n) :
    (fun i => pd (mpoly l r i) (mat x) (mat v)) = mat (l*v*r) := by
  funext i
  simp [mpoly, mat, pd_sum, pd_mul, pd_C, pd_X, Matrix.mul_apply]

theorem invar (H : Subgroup (Mat k n)ˣ) (g : H) (A : Mat k n) (ha : A ∈ alg H) :
    g.val.val * A * (↑(g.val⁻¹) : Mat k n) ∈ alg H := by
  have h := trans (S := pts H) (T := pts H) (x := mat 1) (v := mat A)
    (mpoly g.val.val (↑(g.val⁻¹) : Mat k n))
    (by rintro _ ⟨u,rfl⟩; rw [emat]; exact ⟨g*u*g⁻¹,rfl⟩) ha
  rw [emat, dmat, mul_one, Units.mul_inv] at h
  exact h

theorem rightTan (H : Subgroup (Mat k n)ˣ) (g : H) (V : Mat k n)
    (h : Tang (pts H) (mat g.val.val) (mat V)) :
    V * (↑(g.val⁻¹) : Mat k n) ∈ alg H := by
  have h' := trans (S := pts H) (T := pts H) (x := mat g.val.val) (v := mat V)
    (mpoly 1 (↑(g.val⁻¹) : Mat k n))
    (by rintro _ ⟨u,rfl⟩; rw [emat, one_mul]; exact ⟨u*g⁻¹,rfl⟩) h
  rw [emat, dmat, one_mul, one_mul, Units.mul_inv] at h'
  exact h'

end ODesc
end

-- Source file Orbits.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] {n m : ℕ}

theorem cz {S : Set (τ → k)} {T : Set (σ → k)} {x : τ → k}
    (w : σ → MvPolynomial τ k)
    (hs : ∀ y ∈ S, (fun i => eval y (w i)) ∈ T) (ht : Zcl S x) :
    Zcl T (fun i => eval x (w i)) := by
  intro p hp
  have he (y : τ → k) : eval y (bind₁ w p) = eval (fun i => eval y (w i)) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q h g => simp [h, g]
    | mul_X p i h => simp [h]
  rw [← he]
  apply ht
  intro y hy
  rw [he]
  exact hp _ (hs _ hy)

omit [Field k] in
theorem tupInj : Function.Injective (tup (k := k) (n := n) (m := m)) := by
  intro x y h
  funext i
  ext a b
  exact congrFun h (i,a,b)

theorem actMult (g u : (Mat k n)ˣ) (A : Fin m → Mat k n) :
    conjT g (conjT u A) = conjT (g*u) A := by
  funext i
  simp [conjT, mul_assoc]

theorem actOne (A : Fin m → Mat k n) : conjT 1 A = A := by
  funext i
  simp [conjT]

theorem selfMem (H : Subgroup (Mat k n)ˣ) (A : Fin m → Mat k n) :
    tup A ∈ orb H A := ⟨1,congrArg tup (actOne A)⟩

theorem stay {H : Subgroup (Mat k n)ˣ} (g : H) (A B : Fin m → Mat k n)
    (h : tup B ∈ orb H A) : tup (conjT g.val B) ∈ orb H A := by
  obtain ⟨u,hu⟩ := h
  rw [← tupInj hu, actMult]
  exact ⟨g*u,rfl⟩

theorem cAct {H : Subgroup (Mat k n)ˣ} (g : H) (A B : Fin m → Mat k n)
    (h : Zcl (orb H A) (tup B)) : Zcl (orb H A) (tup (conjT g.val B)) := by
  let w : TX n m → MvPolynomial (TX n m) k := fun i =>
    ∑ z, (∑ y, C (g.val.val i.2.1 y) * X (i.1,y,z)) * C ((↑(g.val⁻¹) : Mat k n) z i.2.2)
  have hw (Y : Fin m → Mat k n) :
      (fun i => eval (tup Y) (w i)) = tup (conjT g.val Y) := by
    funext i
    simp [w, tup, conjT, Matrix.mul_apply]
  rw [← hw]
  apply cz w _ h
  rintro _ ⟨u, rfl⟩
  rw [hw, actMult]
  exact ⟨g*u, rfl⟩

theorem point {S : Set (σ → k)} {x} (h : Zcl S x) (p : MvPolynomial σ k) (hp : eval x p ≠ 0) :
    ∃ y ∈ S, eval y p ≠ 0 := by
  by_contra! hn
  exact hp (h p hn)

theorem meet {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (A B : Fin m → Mat k n) (h : Zcl (orb H A) (tup B))
    (hh : ∃ p : MvPolynomial (TX n m) k, eval (tup B) p ≠ 0 ∧
      ∀ y ∈ orb H A, eval y p ≠ 0 → Zcl (orb H B) y) : tup B ∈ orb H A := by
  obtain ⟨p,hp,hg⟩ := hh
  obtain ⟨y,hy,hn⟩ := point h p hp
  have hk := hg y hy hn
  obtain ⟨g,rfl⟩ := hy
  have hrev := cAct g⁻¹ _ _ hk
  rw [actMult, Subgroup.coe_inv, inv_mul_cancel, actOne] at hrev
  obtain ⟨f,hf,hk'⟩ := principal H hc A
  obtain ⟨_,⟨u,rfl⟩,hfu⟩ := point hrev f hf
  have hfin := stay u⁻¹ _ _ (hk' _ (cAct u _ _ h) hfu)
  rwa [actMult, Subgroup.coe_inv, inv_mul_cancel, actOne] at hfin

end ODesc
end

-- Source file Nil.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open Module Module.End LinearMap Algebra

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

-- Trace argument adapted from Mathlib.Algebra.Lie.CartanCriterion (Janos Wolosz).
private theorem traceTest [IsAlgClosed k] (T : Module.End k (Fin n → k))
    (ht : ∀ (I : Type) [Fintype I] (v : Basis I k (Fin n → k)) (μ : I → k),
      (∀ i, v i ∈ T.maxGenEigenspace (μ i)) →
      ∀ (f : Dual ℚ k) (y : Module.End k (Fin n → k)),
      (∀ i, y (v i) = (f (μ i) : k) • v i) → trace k _ (T * y) = 0) :
    IsNilpotent T := by
  classical
  obtain ⟨a, ha, s, hs, han, hss, he⟩ := T.exists_isNilpotent_isSemisimple
  have hc : Commute a s :=
    commute_of_mem_adjoin_singleton_of_commute hs (commute_of_mem_adjoin_self ha).symm
  let dec := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    s.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  let I := (ν : k) × Fin (finrank k (s.eigenspace ν))
  let v : Basis I k (Fin n → k) := dec.collectedBasis fun μ ↦ finBasis k (s.eigenspace μ)
  let : Fintype I := FiniteDimensional.fintypeBasisIndex v
  let μ : I → k := Sigma.fst
  have hsv (i : I) : s (v i) = μ i • v i :=
    mem_eigenspace_iff.mp (dec.collectedBasis_mem _ i)
  have hv (i : I) : v i ∈ T.maxGenEigenspace (μ i) := by
    obtain ⟨m, hm⟩ := han
    rw [mem_maxGenEigenspace]
    refine ⟨m, ?_⟩
    have eq (r : ℕ) : ((T - μ i • 1) ^ r) (v i) = (a ^ r) (v i) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, he, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          one_apply_eq_self, ← mul_apply_eq_comp s, ← (hc.pow_left r).eq,
          mul_apply_eq_comp, hsv, map_smul, add_sub_cancel_right, pow_succ',
          mul_apply_eq_comp]
    rw [eq, hm, LinearMap.zero_apply]
  suffices h : ∀ i, μ i = 0 by
    have hz : s = 0 := v.ext fun i ↦ by rw [hsv, h, zero_smul, LinearMap.zero_apply]
    rwa [he, hz, add_zero]
  suffices h : ∀ f : Dual ℚ k, ∀ i, f (μ i) = 0 from
    fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun f => h f i
  intro f
  let fμ (i : I) : k := f (μ i)
  let y : Module.End k (Fin n → k) := (Matrix.diagonal fμ).toLin v v
  have hyv (i : I) : y (v i) = fμ i • v i :=
    mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal fμ i v).1
  have hny : Commute a y := by
    suffices y ∈ Algebra.adjoin k {s} from commute_of_mem_adjoin_singleton_of_commute this hc
    rw [adjoin_singleton_eq_range_aeval]
    obtain ⟨q, hq⟩ : ∃ q : Polynomial k, ∀ i, q.eval (μ i) = fμ i :=
      (Polynomial.exists_eval_eq_iff μ fμ).mpr <| by simp [fμ]; grind
    refine ⟨q, v.ext fun i ↦ ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply_of_mem_apply_eq_smul (hsv i), hq, hyv]
  have htr : trace k _ (a * y) = 0 :=
    (isNilpotent_trace_of_isNilpotent (hny.isNilpotent_mul_right han)).eq_zero
  have hts : trace k _ (s * y) = ∑ i, fμ i * μ i := by
    rw [trace_eq_matrix_trace _ v, Matrix.trace]
    exact Finset.sum_congr rfl <| by simp [toMatrix_apply, hyv, hsv]
  have hz := ht I v μ hv f y hyv
  rw [he, add_mul, map_add, htr, hts, zero_add] at hz
  have hz' : ∑ i, f (μ i) • μ i = 0 := by simpa [Rat.smul_def, fμ] using hz
  have hsq : ∑ i, f (μ i) ^ 2 = 0 := by
    simpa only [map_sum, map_zero, map_smul, smul_eq_mul, sq] using f.congr_arg hz'
  exact fun i ↦ eq_zero_of_pow_eq_zero <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq i (Finset.mem_univ _)

section
variable {R : Type} [CommRing R] [Algebra k R]

private def wt (D E : Module.End k R) (f : Dual ℚ k) (a : k) :=
  D.maxGenEigenspace a ⊓ E.eigenspace (f a : k)

private theorem preserve (D E : Module.End k R) (f : Dual ℚ k)
    (V : Submodule k R) (h : ∀ p ∈ V, D p ∈ V)
    (p : R) (hp : p ∈ V) (hs : p ∈ ⨆ a, wt D E f a) : E p ∈ V := by
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hs
  obtain ⟨v, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  let F : Module.End k (R ⧸ V) := V.mapQ V D h
  have hv (i : k) : V.mkQ (v i) ∈ F.maxGenEigenspace i :=
    mapsTo_genEigenspace_of_comp (f := D) (g := F) V.mkQ (by ext; rfl) i ⊤ (v i).property.1
  have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp F.independent_maxGenEigenspace
    s (fun i => V.mkQ (v i)) (fun i _ => hv i) (by rw [← map_sum]; exact (Submodule.Quotient.mk_eq_zero V).mpr hp)
  rw [map_sum]
  refine V.sum_mem fun i hi => ?_
  rw [mem_eigenspace_iff.mp (v i).property.2]
  exact V.smul_mem _ ((Submodule.Quotient.mk_eq_zero V).mp (hz i hi))

omit [CharZero k] in
private theorem genProd (D : Module.End k R)
    (hd : ∀ p q, D (p*q) = D p*q + p*D q) (a b : k)
    (p q : R) (hp : p ∈ D.maxGenEigenspace a) (hq : q ∈ D.maxGenEigenspace b) :
    p*q ∈ D.maxGenEigenspace (a+b) := by
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace _ _ _).mp hp
  obtain ⟨l, hl⟩ := (mem_maxGenEigenspace _ _ _).mp hq
  clear hp hq
  induction m generalizing p q l with
  | zero => simp at hm; simp [hm]
  | succ m ih =>
    induction l generalizing q with
    | zero => simp at hl; simp [hl]
    | succ l jh =>
      have h1 := ih ((D - a • 1) p) q (by rw [← mul_apply_eq_comp, ← pow_succ]; exact hm) (l+1) hl
      have h2 := jh ((D - b • 1) q) (by rw [← mul_apply_eq_comp, ← pow_succ]; exact hl)
      have hh := (D.maxGenEigenspace (a+b)).add_mem h1 h2
      have eq : (D - (a+b) • 1) (p*q) =
          (D - a • 1) p * q + p * (D - b • 1) q := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hd,
          sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
        rw [add_smul]
        abel
      obtain ⟨r, hr⟩ := (mem_maxGenEigenspace _ _ _).mp hh
      exact (mem_maxGenEigenspace _ _ _).mpr ⟨r+1, by rw [pow_succ, mul_apply_eq_comp, eq, hr]⟩
end

open MvPolynomial

private def rowPoly (i : Fin n) : (Fin n → k) →ₗ[k] MvPolynomial (IX n) k where
  toFun v := ∑ j, X (i,j) * C (v j)
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp [Finset.smul_sum, smul_eq_C_mul, mul_left_comm]

omit [CharZero k] in
private theorem rowAct (A : Mat k n) (i : Fin n) :
    (DX A).comp (rowPoly i) = (rowPoly i).comp A.toLin' := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, rowPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    DX_mul, DX_X, DX_C, mul_zero, add_zero, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem wmul (A B : Mat k n) (f : Dual ℚ k)
    (p q : MvPolynomial (IX n) k) (hp : p ∈ ⨆ a, wt (DX A) (DX B) f a)
    (hq : q ∈ ⨆ a, wt (DX A) (DX B) f a) :
    p*q ∈ ⨆ a, wt (DX A) (DX B) f a := by
  let W := ⨆ a, wt (DX A) (DX B) f a
  refine Submodule.iSup_induction _ (motive := fun x => x*q ∈ W) hp ?_ (by simp) ?_
  · intro a x hx
    refine Submodule.iSup_induction _ (motive := fun y => x*y ∈ W) hq ?_ (by simp) ?_
    · intro b y hy
      refine Submodule.mem_iSup_of_mem (a+b) ⟨genProd _ (DX_mul A) a b x y hx.1 hy.1, ?_⟩
      apply mem_eigenspace_iff.mpr
      rw [DX_mul, mem_eigenspace_iff.mp hx.2, mem_eigenspace_iff.mp hy.2,
        map_add, Rat.cast_add, add_smul, smul_mul_assoc, mul_smul_comm]
    · intro y z hy hz
      rw [mul_add]
      exact W.add_mem hy hz
  · intro x y hx hy
    rw [add_mul]
    exact W.add_mem hx hy

private theorem wspan (A B : Mat k n) (f : Dual ℚ k)
    {I : Type} [Fintype I] (v : Basis I k (Fin n → k)) (μ : I → k)
    (hv : ∀ i, v i ∈ maxGenEigenspace A.toLin' (μ i))
    (hy : ∀ i, B.toLin' (v i) = (f (μ i) : k) • v i)
    (p : MvPolynomial (IX n) k) : p ∈ ⨆ a, wt (DX A) (DX B) f a := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine Submodule.mem_iSup_of_mem (0 : k) ⟨?_, ?_⟩
    · apply (mem_maxGenEigenspace _ _ _).mpr
      exact ⟨1, by simp [DX_C]⟩
    · apply mem_eigenspace_iff.mpr
      simp [DX_C]
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    apply wmul _ _ _ _ _ hp
    obtain ⟨i,j⟩ := i
    have hh (x : Fin n → k) : rowPoly i x ∈ ⨆ a, wt (DX A) (DX B) f a := by
      rw [← v.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (μ t) ⟨?_, ?_⟩)
      · exact mapsTo_genEigenspace_of_comp _ (rowAct A i) _ ⊤ (hv t)
      · apply mem_eigenspace_iff.mpr
        rw [← LinearMap.comp_apply, rowAct, LinearMap.comp_apply, hy, map_smul]
    simpa [rowPoly, Pi.single_apply] using hh (Pi.single j 1)

theorem nil {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ) (X : Mat k n) (hx : X ∈ alg H)
    (ht : ∀ Y ∈ alg H, Matrix.trace (X * Y) = 0) : IsNilpotent X := by
  let e : Mat k n ≃ₐ[k] Module.End k (Fin n → k) := Matrix.toLinAlgEquiv'
  suffices h : IsNilpotent (e X) by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, e.injective (by rw [map_pow, hm, map_zero])⟩
  apply traceTest
  intro I _ v μ hv f y hy
  let Y := e.symm y
  have ey : e Y = y := e.apply_symm_apply y
  have hy' : ∀ i, Y.toLin' (v i) = (f (μ i) : k) • v i := by
    change ∀ i, e Y (v i) = _
    rw [ey]
    exact hy
  let V : Submodule k (MvPolynomial (IX n) k) :=
    ⟨⟨⟨{p | Van (pts H) p}, by
        intro p q hp hq g hg
        rw [map_add, hp g hg, hq g hg, add_zero]⟩, by intro g _; simp⟩, by
        intro a p hp g hg
        rw [smul_eq_C_mul, map_mul, hp g hg, mul_zero]⟩
  have hY : Y ∈ alg H := by
    intro p hp
    have hvan : Van (pts H) (DX Y p) :=
      preserve (DX X) (DX Y) f V (DX_Van hx) p hp (wspan X Y f v μ hv hy' p)
    have h := hvan (mat 1) ⟨1, rfl⟩
    rwa [eval_DX, one_mul] at h
  rw [← ey, ← map_mul]
  change trace k _ (X * Y).toLin' = 0
  rw [Matrix.trace_toLin'_eq, ht Y hY]

end ODesc
end

-- Source file UnipExp.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open Polynomial
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

private def arcTerm (A : Mat k n) (i : IX n) (j : ℕ) : k[X] :=
  C ((j.factorial : k)⁻¹ * (A^j) i.1 i.2) * X^j

private def arcE (A : Mat k n) (d : ℕ) (i : IX n) : k[X] :=
  ∑ j ∈ Finset.range (d+1), arcTerm A i j

private theorem arcStep (A : Mat k n) (i : IX n) (j : ℕ) :
    derivative (arcTerm A i (j+1)) =
      ∑ l, arcTerm A (i.1,l) j * C (A l i.2) := by
  unfold arcTerm
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow_succ,
    ← mul_assoc, ← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ A, Matrix.mul_apply]
  have e : (↑j + 1 : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have cancel (b x : k) : ((j + 1 : k) * b)⁻¹ * x * (j + 1) = b⁻¹ * x := by
    rw [mul_inv, mul_right_comm _ x, mul_right_comm _ b⁻¹, inv_mul_cancel₀ e, one_mul]
  rw [cancel]
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_assoc, map_mul]
  ring

private theorem arcFlow (A : Mat k n) {d : ℕ} (hd : A^d = 0) (i : IX n) :
    derivative (arcE A d i) = ∑ l, arcE A d (i.1,l) * C (A l i.2) := by
  unfold arcE
  rw [Finset.sum_range_succ', map_add, map_sum]
  have h : derivative (arcTerm A i 0) = 0 := by simp [arcTerm]
  rw [h, add_zero]
  simp_rw [arcStep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_range_succ, show arcTerm A (i.1,l) d = 0 by simp [arcTerm, hd], add_zero, Finset.sum_mul]

private theorem arcDer (A : Mat k n) {d : ℕ} (hd : A^d = 0) (p : MvPolynomial (IX n) k) :
    derivative (MvPolynomial.aeval (arcE A d) p) =
      MvPolynomial.aeval (arcE A d) (DX A p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [DX_C, Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, derivative_mul, hp, DX_mul, map_add, DX_X, map_sum,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, arcFlow A hd]

omit [CharZero k] in
private theorem arcEval (A : Mat k n) (d : ℕ) (t : k) (p : MvPolynomial (IX n) k) :
    eval t (MvPolynomial.aeval (arcE A d) p) =
      MvPolynomial.eval (fun i => eval t (arcE A d i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem arcVan {H : Subgroup (Mat k n)ˣ} {A : Mat k n} (ha : A ∈ alg H)
    {d : ℕ} (hd : A^d = 0) (p : MvPolynomial (IX n) k) (hp : Van (pts H) p) :
    MvPolynomial.aeval (arcE A d) p = 0 := by
  ext i
  rw [coeff_zero]
  induction i generalizing p with
  | zero =>
    rw [coeff_zero_eq_eval_zero, arcEval]
    have he : (fun i => eval 0 (arcE A d i)) = mat (1 : Mat k n) := by
      funext i
      unfold arcE
      rw [Finset.sum_range_succ']
      simp [eval_finsetSum, arcTerm, mat]
    rw [he]
    exact hp _ ⟨1, rfl⟩
  | succ i ih =>
    have hh := ih _ (DX_Van ha p hp)
    rw [← arcDer A hd, coeff_derivative] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast Nat.succ_ne_zero i)

omit [CharZero k] in
private theorem nilTail {A : Mat k n} (ha : IsNilpotent A) (f : ℕ → k) (d : ℕ) :
    IsNilpotent (∑ j ∈ Finset.range d, f j • A^(j+1)) := by
  apply Commute.isNilpotent_sum fun _ _ => (ha.pow_of_pos (by positivity)).smul _
  intro i j _ _
  exact (((Commute.refl A).pow_pow (i+1) (j+1)).smul_left _).smul_right _

omit [CharZero k] in
private theorem nonzeroTail {A : Mat k n} (ha : IsNilpotent A) (hne : A ≠ 0)
    {f : ℕ → k} (hf : f 0 = 1) (d : ℕ) :
    (∑ j ∈ Finset.range (d+1), f j • A^(j+1)) ≠ 0 := by
  have hu := (nilTail ha (fun j => f (j+1)) d).isUnit_one_add
  rw [Finset.sum_range_succ', hf, one_smul, zero_add, pow_one, add_comm]
  intro hz
  apply hne
  apply hu.mul_left_cancel
  rw [mul_zero, add_mul, one_mul, Finset.sum_mul]
  simp_rw [smul_mul_assoc, ← pow_succ]
  exact hz

theorem unipExp {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (H : Subgroup (Mat k n)ˣ) (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (X : Mat k n) (hx : X ∈ alg H) (hn : IsNilpotent X) (hne : X ≠ 0) :
    ∃ g : H, g ≠ 1 ∧ ∃ f : ℕ → k, ∃ d : ℕ,
      g.val.val - 1 = ∑ i ∈ Finset.range d, f i • X^(i+1) := by
  obtain ⟨d, hd⟩ := hn
  have hnil : IsNilpotent X := ⟨d, hd⟩
  let f : ℕ → k := fun j => ((j+1).factorial : k)⁻¹
  have hf : f 0 = 1 := by simp [f]
  let B := ∑ j ∈ Finset.range (d+1), f j • X^(j+1)
  obtain ⟨g, hg⟩ := (nilTail hnil f (d+1)).isUnit_one_add
  have hval : g.val - 1 = B := by rw [hg, add_sub_cancel_left]
  have hpt : mat g.val = fun i => eval 1 (arcE X (d+1) i) := by
    funext i
    unfold arcE
    rw [Finset.sum_range_succ', hg]
    simp [mat, eval_finsetSum, arcTerm, Matrix.sum_apply, f, add_comm]
  have hmem : g ∈ H := by
    apply hc
    intro p hp
    rw [hpt, ← arcEval, arcVan hx (show X^(d+1) = 0 by rw [pow_succ, hd, zero_mul]) p hp,
      eval_zero]
  refine ⟨⟨g, hmem⟩, ?_, f, d+1, hval⟩
  intro he
  have he' : g = 1 := congrArg Subtype.val he
  apply nonzeroTail hnil hne hf d
  change B = 0
  rw [← hval, he', Units.val_one, sub_self]

end ODesc
end

-- Source file Unip.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
variable {k : Type} [Field k] {n : ℕ}

private theorem engelFlag {A : Type} [Ring A] [Algebra k A] [FiniteDimensional k A]
    (L : Submodule k A)
    (hb : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (hn : ∀ X ∈ L, IsNilpotent X) :
    ∃ R : Submodule k A, L ≤ R ∧ (∀ X ∈ R, ∀ Y ∈ R, X * Y ∈ R) ∧
      ∀ X ∈ R, IsNilpotent X := by
  let _ : LieRing (Module.End k A) := LieRing.ofAssociativeRing
  let f := Algebra.lmul k A
  let K : LieSubalgebra k (Module.End k A) :=
    { L.map f.toLinearMap with
      lie_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨_, hb x hx y hy, ?_⟩
        change f (x * y - y * x) = f x * f y - f y * f x
        rw [map_sub, map_mul, map_mul] }
  have hK : LieModule.IsNilpotent K A := by
    apply (LieModule.isNilpotent_iff_forall' (R := k) (L := K) (M := A)).mpr
    rintro ⟨_, x, hx, rfl⟩
    change IsNilpotent (f x)
    exact (hn x hx).map f
  let F := LieModule.lowerCentralSeries k K A
  have hf : Antitone F := LieModule.antitone_lowerCentralSeries k K A
  let R : Submodule k A :=
    { carrier := {x | ∀ i, ∀ a ∈ F i, x * a ∈ F (i + 1)}
      zero_mem' := (by intro i a _; rw [zero_mul]; exact (F _).zero_mem), add_mem' := by
        intro x y hx hy i a ha
        rw [add_mul]
        exact (F _).add_mem (hx i a ha) (hy i a ha)
      smul_mem' := by
        intro c x hx i a ha
        rw [smul_mul_assoc]
        exact (F _).smul_mem c (hx i a ha) }
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x hx i a ha
    let y : K := ⟨f x, x, hx, rfl⟩
    change ⁅y, a⁆ ∈ LieModule.lowerCentralSeries k K A (i + 1)
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) ha
  · intro x hx y hy i a ha
    rw [mul_assoc]
    exact hx i _ (hf (Nat.le_succ i) (hy i a ha))
  · intro x hx
    obtain ⟨d, hd⟩ := LieModule.IsNilpotent.nilpotent k K A
    have hxpow : ∀ i, x ^ i ∈ F i := by
      intro i
      induction i with
      | zero => exact LieSubmodule.mem_top _
      | succ i ih => rw [pow_succ']; exact hx i _ ih
    refine ⟨d, ?_⟩
    have hm := hxpow d
    change x ^ d ∈ LieModule.lowerCentralSeries k K A d at hm
    rw [hd] at hm
    exact hm

private theorem invMem {A : Type} [Ring A] [Algebra k A] (R : Submodule k A)
    (hm : ∀ X ∈ R, ∀ Y ∈ R, X * Y ∈ R) (hn : ∀ X ∈ R, IsNilpotent X)
    (g : Aˣ) (hg : g.val - 1 ∈ R) : (↑(g⁻¹) : A) - 1 ∈ R := by
  obtain ⟨d, hd⟩ := hn _ hg
  have aux (m : ℕ) (a : A) (ha : a ∈ R) (hz : a * (g.val - 1)^m = 0) :
      a * (↑(g⁻¹) : A) ∈ R := by
    induction m generalizing a with
    | zero =>
      simp only [pow_zero, mul_one] at hz
      rw [hz, zero_mul]
      exact R.zero_mem
    | succ m ih =>
      rw [pow_succ', ← mul_assoc] at hz
      have h := ih _ (hm _ ha _ hg) hz
      rw [mul_assoc, sub_mul, Units.mul_inv, one_mul, mul_sub, mul_one] at h
      simpa only [sub_sub_cancel] using R.sub_mem ha h
  have h := aux d _ hg (by rw [hd, mul_zero])
  rw [sub_mul, Units.mul_inv, one_mul] at h
  simpa using R.neg_mem h

private theorem radical (H : Subgroup (Mat k n)ˣ)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥)
    (R : Submodule k (Mat k n)) (hm : ∀ X ∈ R, ∀ Y ∈ R, X * Y ∈ R)
    (hn : ∀ X ∈ R, IsNilpotent X) (g : H)
    (hg : ∀ b : H, b.val.val * (g.val.val - 1) * (↑(b.val⁻¹) : Mat k n) ∈ R) :
    g = 1 := by
  let U : Subgroup H :=
    { carrier := {u | u.val.val - 1 ∈ R}
      one_mem' := by change (1 : Mat k n) - 1 ∈ R; rw [sub_self]; exact R.zero_mem
      mul_mem' := by
        intro a b ha hb
        change a.val.val - 1 ∈ R at ha
        change b.val.val - 1 ∈ R at hb
        change a.val.val * b.val.val - 1 ∈ R
        have h := R.add_mem (R.add_mem (hm _ ha _ hb) ha) hb
        convert h using 1
        noncomm_ring
      inv_mem' := by
        intro a ha
        exact invMem R hm hn a.val ha }
  have he := hr U.normalCore U.normalCore_normal (fun u => hn _ (U.normalCore_le u.property))
  have hmem : g ∈ U.normalCore := by
    intro b
    change b.val.val * g.val.val * (↑(b.val⁻¹) : Mat k n) - 1 ∈ R
    simpa only [mul_sub, mul_one, sub_mul, Units.mul_inv] using hg b
  rwa [he, Subgroup.mem_bot] at hmem

theorem unip {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥)
    (L : Submodule k (Mat k n)) (hl : L ≤ alg H)
    (hi : ∀ g : H, ∀ X ∈ L, g.val.val * X * (↑(g.val⁻¹) : Mat k n) ∈ L)
    (hb : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (hn : ∀ X ∈ L, IsNilpotent X) : L = ⊥ := by
  obtain ⟨R, hL, hm, hR⟩ := engelFlag L hb hn
  apply eq_bot_iff.mpr
  intro X hx
  change X = 0
  by_contra hne
  obtain ⟨g, hg, f, d, hd⟩ := unipExp H hc X (hl hx) (hn X hx) hne
  apply hg
  apply radical H hr R hm hR
  intro b
  have ha (i : ℕ) : b.val.val * X^(i+1) * (↑(b.val⁻¹) : Mat k n) ∈ R := by
    induction i with
    | zero => rw [pow_one]; exact hL (hi b X hx)
    | succ i ih =>
      have hh := hm _ ih _ (hL (hi b X hx))
      rw [pow_succ X (i+1)]
      simpa only [mul_assoc, Units.inv_mul_cancel_left] using hh
  rw [hd, Finset.mul_sum, Finset.sum_mul]
  apply R.sum_mem
  intro i _
  rw [mul_smul_comm, smul_mul_assoc]
  exact R.smul_mem _ (ha i)

end ODesc
end

-- Source file TraceND.lean by allezgavin, combined as described above.
namespace ODesc

theorem traceND {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) :
    ∀ X ∈ alg H, (∀ Y ∈ alg H, Matrix.trace (X * Y) = 0) → X = 0 := by
  let L : Submodule k (Mat k n) :=
    ⟨⟨⟨{X | X ∈ alg H ∧ ∀ Y ∈ alg H, Matrix.trace (X * Y) = 0}, by
        intro X Y hx hy
        refine ⟨(alg H).add_mem hx.1 hy.1, fun Z hz => ?_⟩
        rw [add_mul, Matrix.trace_add, hx.2 Z hz, hy.2 Z hz, add_zero]⟩,
      ⟨(alg H).zero_mem, by simp⟩⟩, by
        intro a X hx
        refine ⟨(alg H).smul_mem a hx.1, fun Z hz => ?_⟩
        rw [smul_mul_assoc, Matrix.trace_smul, hx.2 Z hz, smul_zero]⟩
  have hL : L = ⊥ := by
    refine unip H hc hr L (fun _ hx => hx.1) ?_ ?_ (fun X hx => nil H X hx.1 hx.2)
    · intro g X hx
      refine ⟨invar H g X hx.1, fun Z hz => ?_⟩
      have hh := hx.2 _ (invar H g⁻¹ Z hz)
      change Matrix.trace (X * ((↑(g.val⁻¹) : Mat k n) * Z * (↑((g.val⁻¹)⁻¹) : Mat k n))) = 0 at hh
      rw [inv_inv] at hh
      simp only [mul_assoc] at hh ⊢
      rw [Matrix.trace_mul_comm]
      simpa only [mul_assoc] using hh
    · intro X hx Y hy
      refine ⟨bracket H X hx.1 Y hy.1, fun Z hz => ?_⟩
      have hh := hx.2 _ (bracket H Y hy.1 Z hz)
      rw [mul_sub, Matrix.trace_sub] at hh
      rw [sub_mul, Matrix.trace_sub, mul_assoc, mul_assoc, Matrix.trace_mul_comm Y,
        mul_assoc]
      exact hh
  intro X hx ht
  have h : X ∈ L := ⟨hx, ht⟩
  rwa [hL, Submodule.mem_bot] at h

end ODesc

-- Source file Project.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
variable {k : Type} [Field k] {n : ℕ}

private def tracePair (S : Submodule k (Mat k n)) :
    Mat k n →ₗ[k] Module.Dual k S where
  toFun X :=
    { toFun := fun Z => Matrix.trace (X * Z.val)
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp }
  map_add' := by
    intro X Y
    ext Z
    simp [add_mul]
  map_smul' := by
    intro c X
    ext Z
    simp

private theorem tpApply (S : Submodule k (Mat k n)) (X : Mat k n) (Y : S) :
    tracePair S X Y = Matrix.trace (X * Y.val) := rfl

private theorem dualSurj {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (L : V →ₗ[k] Module.Dual k V) (h : ∀ v, (∀ w, L v w = 0) → v = 0) :
    Function.Surjective L := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L) (Subspace.dual_finrank_eq (K := k) (V := V)).symm).mp
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  exact h v fun w => LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w

private theorem traceSplit (S : Submodule k (Mat k n))
    (ht : ∀ X ∈ S, (∀ Y ∈ S, Matrix.trace (X * Y) = 0) → X = 0) (X : Mat k n) :
    ∃ Y ∈ S, ∀ Z ∈ S, Matrix.trace ((X - Y) * Z) = 0 := by
  let L := (tracePair S).comp S.subtype
  have hs : Function.Surjective L := by
    apply dualSurj
    intro W h
    apply Subtype.ext
    apply ht W.val W.property
    intro Z hZ
    simpa only [L, LinearMap.comp_apply, Submodule.coe_subtype, tpApply] using h ⟨Z,hZ⟩
  obtain ⟨Y, hY⟩ := hs (tracePair S X)
  refine ⟨Y.val, Y.property, fun Z hZ => ?_⟩
  rw [sub_mul, Matrix.trace_sub, sub_eq_zero]
  simpa only [L, LinearMap.comp_apply, Submodule.coe_subtype, tpApply] using
    (LinearMap.congr_fun hY ⟨Z,hZ⟩).symm

theorem project {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hi : ∀ g : H, ∀ X ∈ alg H, g.val.val * X * (↑(g.val⁻¹) : Mat k n) ∈ alg H)
    (ht : ∀ X ∈ alg H, (∀ Y ∈ alg H, Matrix.trace (X * Y) = 0) → X = 0)
    (X : Mat k n) :
    ∃ Y ∈ alg H, ∀ g : H,
      (X * g.val.val - g.val.val * X) * (↑(g.val⁻¹) : Mat k n) ∈ alg H →
      X * g.val.val - g.val.val * X = Y * g.val.val - g.val.val * Y := by
  obtain ⟨Y, hY, ho⟩ := traceSplit (alg H) ht X
  refine ⟨Y, hY, fun g hg => ?_⟩
  let u := g.val
  let W := X - Y
  have hd : W - u.val * W * (↑(u⁻¹) : Mat k n) ∈ alg H := by
    rw [sub_mul, Units.mul_inv_cancel_right] at hg
    have h := (alg H).sub_mem hg ((alg H).sub_mem hY (hi g Y hY))
    dsimp [W, u]
    rw [mul_sub, sub_mul]
    convert h using 1
    abel
  have hz : W - u.val * W * (↑(u⁻¹) : Mat k n) = 0 := by
    apply ht _ hd
    intro Z hZ
    have hinv : (↑(u⁻¹) : Mat k n) * Z * u.val ∈ alg H := by
      simpa [u] using hi g⁻¹ Z hZ
    rw [sub_mul, Matrix.trace_sub, ho Z hZ]
    rw [mul_assoc u.val W, mul_assoc u.val, Matrix.trace_mul_comm u.val]
    simp only [mul_assoc]
    simpa only [W, mul_assoc, zero_sub, neg_eq_zero] using ho _ hinv
  have hcomm := congrArg (fun z : Mat k n => z * u.val) (sub_eq_zero.mp hz)
  simp only [Units.inv_mul_cancel_right, W, sub_mul, mul_sub, u] at hcomm
  rw [sub_eq_iff_eq_add] at hcomm
  rw [hcomm]
  abel

end ODesc
end

-- Source file GLTan.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open MvPolynomial Module
variable {k σ : Type} [Field k] [Fintype σ] {r n m : ℕ}

private theorem glSum {ι : Type} [Fintype ι] (p : ι → MvPolynomial σ k) (x v : σ → k) :
    pd (∑ i, p i) x v = ∑ i, pd (p i) x v := by
  simp only [pd, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem glDet (M : Matrix (Fin (r+1)) (Fin (r+1)) (MvPolynomial σ k)) (x v : σ → k)
    (hz : ∀ i, eval x (M i 0) = 0)
    (hd : ∀ i, pd (M i 0) x v = if i = 0 then 1 else 0)
    (he : ∀ i j : Fin r, eval x (M i.succ j.succ) = if i = j then 1 else 0) :
    pd M.det x v = 1 := by
  have hm : (eval x).mapMatrix (M.submatrix (0 : Fin (r+1)).succAbove Fin.succ) = 1 := by
    ext i j
    simp [RingHom.mapMatrix_apply, he, Matrix.one_apply]
  rw [Matrix.det_succ_column_zero, glSum, Finset.sum_eq_single (0 : Fin (r+1))]
  · rw [pd_mul, pd_mul, hz, hd, RingHom.map_det, hm]
    simp [hz]
  · intro i _ hi
    simp [pd_mul, hz, hd, hi]
  · simp

private theorem glRow (f : (σ → k) →ₗ[k] k) (x v : σ → k) :
    ∃ p : MvPolynomial σ k, (∀ y, eval y p = f y - f x) ∧ pd p x v = f v := by
  let b := Pi.basisFun k σ
  have eq (y : σ → k) : ∑ i, y i * f (b i) = f y := by
    simpa [b] using congrArg f (b.sum_repr y)
  refine ⟨(∑ i, X i * C (f (b i))) + C (-f x), ?_, ?_⟩
  · intro y
    simp [eq, sub_eq_add_neg]
  · rw [pd_add, pd_C]
    simp [glSum, pd_mul, pd_C, pd_X, eq]

omit [Fintype σ] in
private theorem glRows (S : Submodule k (σ → k)) (v : σ → k) (hv : v ∉ S)
    (b : Basis (Fin r) k S) :
    ∃ f : Fin (r+1) → ((σ → k) →ₗ[k] k),
      (∀ i, f i v = if i = 0 then 1 else 0) ∧
      (∀ i j : Fin r, f i.succ (b j) = if i = j then 1 else 0) := by
  obtain ⟨g, hg, hS⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨u, hu⟩ := b.equivFun.toLinearMap.exists_extend
  let a := (g v)⁻¹ • g
  have ha : a v = 1 := by simp [a, hg]
  let c (i : Fin r) : (σ → k) →ₗ[k] k := (LinearMap.proj i).comp u
  refine ⟨Fin.cons a (fun i => c i - c i v • a), ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ j => simp [ha]
  · intro i j
    have h1 : g (b j) = 0 := hS (b j).property
    have h2 : u (b j) = b.equivFun (b j) := LinearMap.congr_fun hu (b j)
    simp [c, a, h1, h2, Basis.equivFun_self, eq_comm]

private theorem glMinor (S : Set (σ → k)) (x v : σ → k) (ht : Tang S x v)
    (W : Submodule k (σ → k)) (b : Basis (Fin r) k W) (hr : r = finrank k W)
    (T : Fin r → (σ → k) →ₗ[k] (σ → k))
    (h : ∀ y ∈ S, ∃ g : (σ → k) →ₗ[k] (σ → k), y - x ∈ LinearMap.range (g.comp W.subtype) ∧
      ∀ j, T j y - T j x + (b j : σ → k) ∈ LinearMap.range (g.comp W.subtype)) :
    v ∈ W := by
  by_contra hv
  obtain ⟨f, hf, he⟩ := glRows W v hv b
  choose P hP dP using fun i => glRow (f i) x v
  choose Q hQ _ using fun i j => glRow ((f i).comp (T j)) x v
  let M : Matrix (Fin (r+1)) (Fin (r+1)) (MvPolynomial σ k) :=
    Matrix.of fun i => Fin.cons (P i) (fun j => Q i j + C (f i (b j)))
  have d : pd M.det x v = 1 := by
    apply glDet
    · intro i
      simp [M, hP]
    · intro i
      simp [M, dP, hf]
    · intro i j
      simp [M, hQ, he]
  suffices Van S M.det from one_ne_zero (d.symm.trans (ht _ this))
  intro y hy
  obtain ⟨g, h0, h1⟩ := h y hy
  let u : Fin (r+1) → (σ → k) := Fin.cons (y - x) (fun j => T j y - T j x + (b j : σ → k))
  have hu (i) : u i ∈ LinearMap.range (g.comp W.subtype) := by
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => simpa [u] using h1 j
  choose w hw using hu
  rw [RingHom.map_det]
  by_contra hn
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero hn
  have eq : ((eval y).mapMatrix M).col = ⇑((LinearMap.pi f).comp (g.comp W.subtype)) ∘ w := by
    funext j i
    change eval y (M i j) = f i ((g.comp W.subtype) (w j))
    rw [hw]
    cases j using Fin.cases with
    | zero => simp [M, hP, u]
    | succ j => simp [M, hQ, u]
  rw [eq] at hi
  have hh := (LinearIndependent.of_comp _ hi).fintype_card_le_finrank
  rw [Fintype.card_fin, ← hr] at hh
  exact Nat.not_succ_le_self _ hh

private def glM (x : TX n m → k) (i : Fin m) : Mat k n :=
  Matrix.of fun a b => x (i,a,b)

omit [Field k] in
private theorem glExt {x y : TX n m → k} (h : ∀ i, glM x i = glM y i) : x = y := by
  funext ⟨i,a,b⟩
  exact congrArg (fun M : Mat k n => M a b) (h i)

private theorem glAdd (x y : TX n m → k) (i : Fin m) :
    glM (x+y) i = glM x i + glM y i := rfl
private theorem glSub (x y : TX n m → k) (i : Fin m) :
    glM (x-y) i = glM x i - glM y i := rfl
private theorem glSmul (c : k) (x : TX n m → k) (i : Fin m) :
    glM (c • x) i = c • glM x i := rfl

private def glL (g : Mat k n) : (TX n m → k) →ₗ[k] (TX n m → k) where
  toFun x := tup fun i => g * glM x i
  map_add' x y := by
    apply glExt
    intro i
    change g * glM (x+y) i = g * glM x i + g * glM y i
    rw [glAdd, mul_add]
  map_smul' c x := by
    apply glExt
    intro i
    change g * glM (c • x) i = c • (g * glM x i)
    rw [glSmul, Matrix.mul_smul]

private def glR (g : Mat k n) : (TX n m → k) →ₗ[k] (TX n m → k) where
  toFun x := tup fun i => glM x i * g
  map_add' x y := by
    apply glExt
    intro i
    change glM (x+y) i * g = glM x i * g + glM y i * g
    rw [glAdd, add_mul]
  map_smul' c x := by
    apply glExt
    intro i
    change glM (c • x) i * g = c • (glM x i * g)
    rw [glSmul, Matrix.smul_mul]

private def glC (x : TX n m → k) : Mat k n →ₗ[k] (TX n m → k) where
  toFun z := tup fun i => glM x i * z - z * glM x i
  map_add' z w := by
    apply glExt
    intro i
    change glM x i * (z+w) - (z+w) * glM x i =
      glM x i * z - z * glM x i + (glM x i * w - w * glM x i)
    rw [mul_add, add_mul]
    abel
  map_smul' c z := by
    apply glExt
    intro i
    change glM x i * (c • z) - (c • z) * glM x i = c • (glM x i * z - z * glM x i)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private theorem glConj (A : Fin m → Mat k n) {x y : TX n m → k}
    (hx : x ∈ orb ⊤ A) (hy : y ∈ orb ⊤ A) :
    ∃ g : (Mat k n)ˣ, ∀ i, glM y i = g.val * glM x i * (↑(g⁻¹) : Mat k n) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨b.val * a.val⁻¹, fun i => ?_⟩
  change conjT b.val A i = _ * conjT a.val A i * _
  simp [conjT, mul_assoc]

private theorem glCol (x y : TX n m → k) (g : (Mat k n)ˣ)
    (h : ∀ i, glM y i = g.val * glM x i * (↑(g⁻¹) : Mat k n)) (z : Mat k n) :
    glR z y - glR z x + glC x z ∈
      LinearMap.range ((glL g.val).comp (LinearMap.range (glC x)).subtype) := by
  let w := (↑(g⁻¹) : Mat k n) * z
  refine ⟨⟨glC x w, w, rfl⟩, ?_⟩
  apply glExt
  intro i
  change g.val * (glM x i * w - w * glM x i) =
    glM y i * z - glM x i * z + (glM x i * z - z * glM x i)
  rw [h, mul_sub]
  simp [w, mul_assoc]

theorem glTan {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n m : ℕ} (A : Fin m → Mat k n)
    (x v : TX n m → k) (hx : x ∈ orb ⊤ A) (ht : Tang (orb ⊤ A) x v) :
    ∃ X : Mat k n, ∀ i a b, v (i,a,b) =
      (X * Matrix.of (fun u w => x (i,u,w)) - Matrix.of (fun u w => x (i,u,w)) * X) a b := by
  let W := LinearMap.range (glC x)
  let b := finBasis k W
  choose z hz using fun j => (b j).property
  have hv : v ∈ W := by
    apply glMinor _ _ _ ht W b rfl (fun j => glR (z j))
    intro y hy
    obtain ⟨g, hg⟩ := glConj A hx hy
    refine ⟨glL g.val, ?_, ?_⟩
    · have er (t : TX n m → k) : glR 1 t = t := by
        apply glExt
        intro i
        exact mul_one (glM t i)
      have ec : glC x 1 = 0 := by
        apply glExt
        intro i
        change glM x i * 1 - 1 * glM x i = 0
        simp
      simpa only [er, ec, add_zero] using glCol x y g hg 1
    · intro j
      rw [← hz j]
      exact glCol x y g hg _
  obtain ⟨w, rfl⟩ := hv
  refine ⟨-w, fun i a c => ?_⟩
  change (glM x i * w - w * glM x i) a c = (-w * glM x i - glM x i * -w) a c
  rw [neg_mul, mul_neg, neg_sub_neg]

end ODesc
end

-- Source file CutTan.lean by allezgavin, combined as described above.
namespace ODesc

theorem cutTan {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ) {m : ℕ}
    (ht : ∀ X ∈ alg H, (∀ Y ∈ alg H, Matrix.trace (X * Y) = 0) → X = 0)
    (B : Fin m → Mat k n) (bh : ∀ i, mat (B i) ∈ pts H)
    (v : TX n m → k) (hv : Tang (orb ⊤ B) (tup B) v)
    (hg : ∀ i, Tang (pts H) (mat (B i)) (fun j => v (i,j))) :
    ∃ Y ∈ alg H, ∀ i : TX n m, v i = (Y * B i.1 - B i.1 * Y) i.2.1 i.2.2 := by
  have hB : tup B ∈ orb ⊤ B := by
    refine ⟨1, ?_⟩
    funext i
    simp [tup, conjT]
  obtain ⟨X, hX⟩ := glTan B (tup B) v hB hv
  change ∀ i a b, v (i,a,b) = (X * B i - B i * X) a b at hX
  obtain ⟨Y, hY, hp⟩ := project H (invar H) ht X
  refine ⟨Y, hY, ?_⟩
  rintro ⟨i,a,b⟩
  change v (i,a,b) = (Y * B i - B i * Y) a b
  obtain ⟨g, he⟩ := bh i
  have hb : B i = g.val.val := by
    ext u w
    exact (congrFun he (u,w)).symm
  have h := hg i
  have heq : (fun j : IX n => v (i,j)) = mat (X * B i - B i * X) := by
    funext j
    exact hX i j.1 j.2
  rw [heq, hb] at h
  rw [hX, hb, hp g (rightTan H g _ h)]

end ODesc

-- Source file Germ.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open MvPolynomial

private theorem g_det {R : Type} [CommRing R] [IsNoetherianRing R]
    (I J m : Ideal R) (hi : I ≤ J) (h : ∀ n : ℕ, J ≤ I ⊔ m ^ n) :
    ∃ p : R, p - 1 ∈ m ∧ ∀ f ∈ J, p * f ∈ I := by
  obtain ⟨n, hn⟩ := m.exists_pow_inf_eq_pow_smul J
  have ha := hn (n + 1) (by omega)
  change m ^ (n+1) * ⊤ ⊓ J = m ^ (n+1-n) * (m ^ n * ⊤ ⊓ J) at ha
  rw [Ideal.mul_top, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at ha
  have hj : J ≤ I ⊔ m • J := by
    intro f hf
    obtain ⟨a, ha', b, hb, rfl⟩ := Submodule.mem_sup.mp (h (n+1) hf)
    have hbj : b ∈ J := by simpa using J.sub_mem hf (hi ha')
    have hc : b ∈ m ^ (n+1) ⊓ J := ⟨hb, hbj⟩
    rw [ha] at hc
    exact Submodule.mem_sup.mpr ⟨a, ha', b, (Ideal.mul_mono (le_refl m) inf_le_right) hc, rfl⟩
  obtain ⟨p, hp, hp'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian J) le_rfl hj
  exact ⟨p, hp, fun f hf => hp' (Submodule.smul_mem_pointwise_smul f p J hf)⟩

variable {k σ : Type} [Field k] [Fintype σ]

private def gE (x : σ → k) (W : σ → σ → MvPolynomial σ k)
    (f : MvPolynomial σ k) := ∑ i, (X i - C (x i)) * D (W i) f

private theorem g_pow (x : σ → k) (W : σ → σ → MvPolynomial σ k)
    (I m : Ideal (MvPolynomial σ k)) (hz : ∀ i, X i - C (x i) ∈ m)
    (hE : ∀ f ∈ m, gE x W f - f ∈ I ⊔ m ^ 2)
    (n : ℕ) (f : MvPolynomial σ k) (hf : f ∈ m ^ n) :
    gE x W f - (n : MvPolynomial σ k) * f ∈ I ⊔ m ^ (n+1) := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_one]
    apply (show m ≤ I ⊔ m from le_sup_right)
    exact m.sum_mem fun i _ => m.mul_mem_right _ (hz i)
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      have h1 := Ideal.mul_mem_mul (ih a ha) hb
      have h2 := Ideal.mul_mem_mul ha (hE b hb)
      rw [Ideal.sup_mul, ← pow_succ] at h1
      rw [Ideal.mul_sup, ← pow_add] at h2
      have he : gE x W (a*b) = gE x W a*b + a*gE x W b := by
        simp only [gE, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [D_mul]; ring
      rw [he, Nat.cast_succ]
      have l1 : I*m ⊔ m^(n+1+1) ≤ I ⊔ m^(n+1+1) := sup_le_sup Ideal.mul_le_left le_rfl
      have l2 : m^n*I ⊔ m^(n+2) ≤ I ⊔ m^(n+2) := sup_le_sup Ideal.mul_le_right le_rfl
      convert add_mem (l1 h1) (l2 h2) using 1
      ring
    · intro a b ha hb
      have he : gE x W (a+b) = gE x W a + gE x W b := by
        simp only [gE, map_add, mul_add, Finset.sum_add_distrib]
      rw [he, mul_add, add_sub_add_comm]
      exact add_mem ha hb

omit [Fintype σ] in
private theorem g_scale (x : σ → k) (φ : MvPolynomial σ k →ₗ[k] k)
    (hk : ∀ a b, eval x a = 0 → eval x b = 0 → φ (a*b) = 0)
    (a b : MvPolynomial σ k) (ha : eval x a = 0) :
    φ (a*b) = eval x b * φ a := by
  have hp := hk a (b - C (eval x b)) ha (by simp)
  rw [mul_sub, map_sub, sub_eq_zero, mul_comm a (C _), ← smul_eq_C_mul, map_smul] at hp
  exact hp

private theorem g_taylor (x : σ → k) (φ : MvPolynomial σ k →ₗ[k] k)
    (hk : ∀ a b, eval x a = 0 → eval x b = 0 → φ (a*b) = 0)
    (p : MvPolynomial σ k) :
    φ (p - C (eval x p)) = pd p x (fun i => φ (X i - C (x i))) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pd_C]
  | add p q hp hq =>
    rw [pd_add, map_add, map_add, add_sub_add_comm, map_add, hp, hq]
  | mul_X p i hp =>
    rw [pd_mul, pd_X, map_mul, eval_X, map_mul,
      show p * X i - C (eval x p) * C (x i) =
        (p - C (eval x p)) * X i + (X i - C (x i)) * C (eval x p) by ring,
      map_add, g_scale x φ hk _ _ (by simp), g_scale x φ hk _ _ (by simp),
      eval_X, eval_C, hp, mul_comm (x i)]

private theorem g_lift [DecidableEq σ] (S T : Set (σ → k)) (x : σ → k)
    (h : ∀ v, Tang S x v → ∃ w : σ → MvPolynomial σ k,
      (∀ i, eval x (w i) = v i) ∧ (∀ y ∈ T, Tang T y (fun i => eval y (w i)))) :
    ∃ W : σ → σ → MvPolynomial σ k,
      (∀ i f, Van T f → Van T (D (W i) f)) ∧
      ∀ v, Tang S x v → ∀ f : MvPolynomial σ k,
        ∑ i, eval x (D (W i) f) * v i = pd f x v := by
  let V : Submodule k (σ → k) :=
    { carrier := {v | Tang S x v}
      zero_mem' := by intro p _; simp [pd], add_mem' := by
        intro v w hv hw p hp
        simpa [pd, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) (hv p hp) (hw p hp)
      smul_mem' := by
        intro c v hv p hp
        simpa [pd, Finset.mul_sum, mul_left_comm, mul_assoc] using congrArg (c * ·) (hv p hp) }
  obtain ⟨P,hP⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let R := V.subtype.comp P
  let e : σ → σ → k := fun i => Pi.single i 1
  choose W hw ht using fun i => h (R (e i)) (P (e i)).property
  refine ⟨W, ?_, ?_⟩
  · intro i f hf y hy
    rw [eval_D]
    exact ht i y hy f hf
  intro v hv f
  have hsum : ∑ i, v i • e i = v := by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hfix : R v = v := by
    have hp := LinearMap.congr_fun hP (⟨v,hv⟩ : V)
    exact congrArg V.subtype hp
  have hr : ∑ i, v i • R (e i) = v := by simpa only [map_sum, map_smul, hfix] using congrArg R hsum
  simp only [eval_D, hw, pd, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← congrFun hr j, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

private theorem g_first (S : Set (σ → k)) (x : σ → k)
    (I m : Ideal (MvPolynomial σ k)) (hc : Zcl S x)
    (hi : ∀ p, Van S p → p ∈ I)
    (hm : ∀ p, p ∈ m ↔ eval x p = 0)
    (W : σ → σ → MvPolynomial σ k)
    (hw : ∀ v, Tang S x v → ∀ f : MvPolynomial σ k,
        ∑ i, eval x (D (W i) f) * v i = pd f x v) :
    ∀ f ∈ m, gE x W f - f ∈ I ⊔ m ^ 2 := by
  intro f hf
  let N := I ⊔ m ^ 2
  by_contra hn
  obtain ⟨φ, hne, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := N.restrictScalars k) hn inferInstance
  have kill : ∀ a ∈ N, φ a = 0 := by
    intro a ha
    have hz : φ a ∈ (N.restrictScalars k).map φ := Submodule.mem_map_of_mem ha
    rwa [hφ, Submodule.mem_bot] at hz
  have hk : ∀ a b, eval x a = 0 → eval x b = 0 → φ (a*b) = 0 := by
    intro a b ha hb
    apply kill
    apply (show m^2 ≤ N from le_sup_right)
    rw [pow_two]
    exact Ideal.mul_mem_mul ((hm a).mpr ha) ((hm b).mpr hb)
  let v := fun i => φ (X i - C (x i))
  have hv : Tang S x v := by
    intro p hp
    change pd p x (fun i => φ (X i - C (x i))) = 0
    rw [← g_taylor x φ hk, hc p hp, map_zero, sub_zero]
    exact kill p ((show I ≤ N from le_sup_left) (hi p hp))
  apply hne
  rw [map_sub, sub_eq_zero, gE, map_sum]
  calc
    _ = ∑ i, eval x (D (W i) f) * v i := Finset.sum_congr rfl fun i _ =>
      g_scale x φ hk _ _ (by simp)
    _ = pd f x v := hw v hv f
    _ = φ f := by simpa only [map_zero, sub_zero, (hm f).mp hf] using (g_taylor x φ hk f).symm

private def gIdeal (S : Set (σ → k)) : Ideal (MvPolynomial σ k) := {
  carrier := {f | Van S f}, add_mem' := by
    intro f g hf hg y hy
    rw [map_add, hf y hy, hg y hy, add_zero]
  zero_mem' := by intro x _; simp
  smul_mem' := by
    intro a f hf y hy
    rw [smul_eq_mul, map_mul, hf y hy, mul_zero] }

private theorem g_all [CharZero k] (x : σ → k) (T : Set (σ → k))
    (I m : Ideal (MvPolynomial σ k)) (hi : I ≤ gIdeal T)
    (hm : gIdeal T ≤ m) (hz : ∀ i, X i - C (x i) ∈ m)
    (W : σ → σ → MvPolynomial σ k)
    (hw : ∀ i f, Van T f → Van T (D (W i) f))
    (hE : ∀ f ∈ m, gE x W f - f ∈ I ⊔ m ^ 2) :
    ∀ n : ℕ, gIdeal T ≤ I ⊔ m ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simpa using hm.trans (show m ≤ I ⊔ m from le_sup_right)
    intro f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (ih hf)
    have hbt : b ∈ gIdeal T := by simpa using (gIdeal T).sub_mem hf (hi ha)
    let N := I ⊔ m ^ (n+1)
    have hl : I ≤ N := le_sup_left
    have hge : gE x W b ∈ N := by
      apply N.sum_mem
      intro i _
      have hp := Ideal.mul_mem_mul (ih (show D (W i) b ∈ gIdeal T from hw i b hbt)) (hz i)
      rw [Ideal.sup_mul, ← pow_succ, mul_comm (D _ _)] at hp
      exact (show I*m ⊔ m^(n+1) ≤ N from sup_le_sup Ideal.mul_le_left le_rfl) hp
    have hnb : (n : MvPolynomial σ k) * b ∈ N := by
      simpa using N.sub_mem hge (g_pow x W I m hz hE n b hb)
    apply N.add_mem (hl ha)
    have hunit : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hh := N.mul_mem_left (C (n : k)⁻¹) hnb
    rwa [← mul_assoc, ← map_natCast C, ← map_mul, inv_mul_cancel₀ hunit, map_one, one_mul] at hh

theorem germ {k σ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype σ] [DecidableEq σ]
    (S T : Set (σ → k)) (x : σ → k) (hx : x ∈ T) (hc : Zcl S x)
    (h : ∀ v, Tang (S ∪ T) x v → ∃ w : σ → MvPolynomial σ k,
      (∀ i, eval x (w i) = v i) ∧ (∀ y ∈ T, Tang T y (fun i => eval y (w i)))) :
    ∃ p : MvPolynomial σ k, eval x p ≠ 0 ∧ ∀ y ∈ S, eval y p ≠ 0 → Zcl T y := by
  let m := RingHom.ker (eval x)
  let I := gIdeal (S ∪ T)
  have hi : I ≤ gIdeal T := fun _ hf y hy => hf y (.inr hy)
  have hm : gIdeal T ≤ m := fun _ hf => hf x hx
  have hz : ∀ i, X i - C (x i) ∈ m := fun i => by
    change eval x _ = 0
    simp
  have hc' : Zcl (S ∪ T) x := fun p hp => hc p fun y hy => hp y (.inl hy)
  obtain ⟨W,hw,hv⟩ := g_lift (S ∪ T) T x h
  have hE := g_first (S ∪ T) x I m hc' (fun _ hp => hp) (fun _ => Iff.rfl) W hv
  obtain ⟨p,hp,hf⟩ := g_det I (gIdeal T) m hi (g_all x T I m hi hm hz W hw hE)
  change eval x (p - 1) = 0 at hp
  rw [map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p, by rw [hp]; exact one_ne_zero, ?_⟩
  intro y hy hpy f hft
  have he := hf f hft y (.inl hy)
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hpy

end ODesc
end

-- Source file ReduceT.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] {n m : ℕ}

private theorem allPts (H : Subgroup (Mat k n)ˣ) (A : Fin m → Mat k n)
    (ha : ∀ i, mat (A i) ∈ pts H) (x : TX n m → k) (hx : x ∈ orb H A) (i : Fin m) :
    (fun j => x (i,j)) ∈ pts H := by
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨u,hu⟩ := ha i
  have e : A i = u.val.val := by
    ext a b
    exact (congrFun hu (a,b)).symm
  refine ⟨g*u*g⁻¹, ?_⟩
  funext j
  change _ = (g.val.val * A i * _) j.1 j.2
  rw [e]
  rfl

theorem reduceT {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥)
    (A : Fin m → H) (g : (Mat k n)ˣ) :
    let a := fun i => (A i).val.val
    let B := conjT g a
    Zcl (orb H a) (tup B) →
    ∀ v, Tang (orb H a ∪ orb H B) (tup B) v →
    ∃ Y ∈ alg H, ∀ i : TX n m, v i = (Y * B i.1 - B i.1 * Y) i.2.1 i.2.2 := by
  intro a B h v hv
  have ha (i : Fin m) : mat (a i) ∈ pts H := ⟨A i,rfl⟩
  let w (i : Fin m) : IX n → MvPolynomial (TX n m) k := fun j => X (i,j)
  have hw (C : Fin m → Mat k n) (i : Fin m) :
      (fun j => eval (tup C) (w i j)) = mat (C i) := by
    funext j
    simp [w,tup,mat]
  have hb (i : Fin m) : mat (B i) ∈ pts H := by
    have hcl : Zcl (pts H) (mat (B i)) := by
      rw [← hw]
      apply cz (w i) _ h
      intro x hx
      simpa [w] using allPts H a ha x hx i
    let u := g * (A i).val * g⁻¹
    exact ⟨⟨u, hc u hcl⟩,rfl⟩
  apply cutTan H (traceND H hc hr) B hb v
  · intro p hp
    apply hv
    rintro _ (⟨u,rfl⟩|⟨u,rfl⟩)
    · apply hp
      refine ⟨⟨u.val * g⁻¹,Subgroup.mem_top _⟩,?_⟩
      change tup (conjT (u.val * g⁻¹) (conjT g a)) = _
      rw [actMult, inv_mul_cancel_right]
    · exact hp _ ⟨⟨u.val,Subgroup.mem_top _⟩,rfl⟩
  · intro i
    have he : (fun j => pd (w i j) (tup B) v) = (fun j => v (i,j)) := by
      funext j
      exact pd_X _ _ _
    rw [← hw, ← he]
    apply trans (w i) _ hv
    rintro x (hx|hx)
    · simpa [w] using allPts H a ha x hx i
    · simpa [w] using allPts H B hb x hx i

end ODesc
end

-- Source file FieldT.lean by allezgavin, combined as described above.
noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] [Fintype σ] [Fintype τ] {n m : ℕ}

private theorem ft_lift {ι : Type} (a : ι → σ → k) (b : ι → τ → k)
    (x v : σ → k) (y u : τ → k) (N : τ → MvPolynomial σ k) (d : MvPolynomial σ k)
    (he : ∀ g i, eval (a g) (N i) = eval (a g) d * b g i)
    (hd : eval x d = 1) (hn : ∀ i, eval x (N i) = y i)
    (hp : ∀ i, pd (N i) x v = pd d x v * y i + u i)
    (p : MvPolynomial τ k) :
    ∃ P Q : MvPolynomial σ k,
      (∀ g, eval (a g) P = eval (a g) Q * eval (b g) p) ∧
      eval x Q = 1 ∧ eval x P = eval y p ∧
      pd P x v = pd Q x v * eval y p + pd p y u := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, C 1, by simp, by simp, by simp, by rw [pd_C, pd_C, pd_C, zero_mul, zero_add]⟩
  | add p q ih jh =>
    obtain ⟨P,Q,h,hQ,hP,h'⟩ := ih
    obtain ⟨R,S,r,hS,hR,r'⟩ := jh
    refine ⟨P*S+Q*R,Q*S,?_,by simp [hQ,hS],by simp [hP,hR,hQ,hS],?_⟩
    · intro g
      rw [map_add, map_mul, map_mul, map_mul, map_add, h, r]
      ring
    rw [pd_add, pd_mul, pd_mul, pd_mul, h', r', hQ, hP, hS, hR, map_add, pd_add]
    ring
  | mul_X p i ih =>
    obtain ⟨P,Q,h,hQ,hP,h'⟩ := ih
    refine ⟨P*N i,Q*d,?_,by simp [hQ,hd],by simp [hP,hn],?_⟩
    · intro g
      rw [map_mul, map_mul, map_mul, h, he, eval_X]
      ring
    rw [pd_mul, pd_mul, pd_mul, h', hQ, hP, hd, hn, hp, map_mul, eval_X, pd_X]
    ring

private def ftX (k : Type) [Field k] (n : ℕ) : Mat (MvPolynomial (IX n) k) n :=
  Matrix.of fun i j => X (i,j)

private theorem ft_ev (A : Mat k n) : (eval (mat A)).mapMatrix (ftX k n) = A := by
  ext i j
  simp [RingHom.mapMatrix_apply, ftX, mat]

private def ftN (B : Mat k n) := ftX k n * C.mapMatrix B * (ftX k n).adjugate

private theorem ft_ne (B A : Mat k n) :
    (eval (mat A)).mapMatrix (ftN B) = A * B * A.adjugate := by
  have hc : (eval (mat A)).mapMatrix (C.mapMatrix B) = B := by
    ext i j
    simp [RingHom.mapMatrix_apply]
  rw [ftN, map_mul, map_mul, hc, RingHom.map_adjugate, ft_ev]

private theorem ft_n1 (B : Mat k n) (i j : Fin n) :
    eval (mat 1) (ftN B i j) = B i j := by
  have h := ft_ne B 1
  rw [one_mul, Matrix.adjugate_one, mul_one] at h
  exact congrArg (fun M => M i j) h

private theorem ft_nu (B : Mat k n) (g : (Mat k n)ˣ) (i j : Fin n) :
    eval (mat g.val) (ftN B i j) =
      eval (mat g.val) (ftX k n).det * (g.val * B * (↑(g⁻¹) : Mat k n)) i j := by
  have h := ft_ne B g.val
  have ha : g.val.adjugate = g.val.det • (↑(g⁻¹) : Mat k n) := by
    calc
      _ = g.val.adjugate * g.val * (↑(g⁻¹) : Mat k n) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  rw [ha, mul_smul_comm] at h
  rw [RingHom.map_det, ft_ev]
  exact congrArg (fun M => M i j) h

private theorem ft_der (B Y : Mat k n) (i j : Fin n) :
    pd (ftN B i j) (mat 1) (mat Y) =
      pd (ftX k n).det (mat 1) (mat Y) * B i j + (Y * B - B * Y) i j := by
  have hm : ftN B * ftX k n = (ftX k n).det • (ftX k n * C.mapMatrix B) := by
    rw [ftN, mul_assoc, Matrix.adjugate_mul, mul_smul_comm, mul_one]
  have he := congrArg (fun M => M i j) hm
  simp only [Matrix.smul_apply, smul_eq_mul] at he
  have h := congrArg (fun p => pd p (mat 1) (mat Y)) he
  rw [pd_mul, RingHom.map_det, ft_ev, Matrix.det_one, Matrix.mul_apply, Matrix.mul_apply,
    pd_sum, pd_sum, map_sum] at h
  simp only [pd_mul, map_mul, ft_n1, ftX, Matrix.of_apply, eval_X, pd_X, mat,
    RingHom.mapMatrix_apply, Matrix.map_apply, pd_C, eval_C, Matrix.one_apply,
    mul_ite, ite_mul, zero_mul, mul_zero, one_mul, mul_one, add_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact (eq_sub_of_add_eq h).trans (by unfold ftX; ring)

private theorem ft_tan (H : Subgroup (Mat k n)ˣ) (B : Fin m → Mat k n)
    (Y : Mat k n) (hy : Y ∈ alg H) (g : H) :
    Tang (orb H B) (tup (conjT g.val B)) (tup fun i =>
      Y * conjT g.val B i - conjT g.val B i * Y) := by
  let A := conjT g.val B
  intro p hp
  obtain ⟨P,Q,he,_,_,hd⟩ := ft_lift (fun r : H => mat r.val.val)
    (fun r => tup (conjT r.val A)) (mat 1) (mat Y) (tup A)
    (tup fun i => Y * A i - A i * Y) (fun i => ftN (A i.1) i.2.1 i.2.2)
    (ftX k n).det (fun r i => ft_nu _ _ _ _) (by rw [RingHom.map_det, ft_ev, Matrix.det_one])
    (fun i => ft_n1 _ _ _) (fun i => ft_der _ _ _ _) p
  have hv : Van (pts H) P := by
    rintro _ ⟨r,rfl⟩
    have hg : conjT r.val A = conjT (r*g).val B := by
      funext i
      simp [A, conjT, mul_assoc]
    rw [he r, hg, hp _ ⟨r*g,rfl⟩, mul_zero]
  have hz := hy P hv
  have ha : eval (tup A) p = 0 := hp _ ⟨g,rfl⟩
  rw [ha, mul_zero, zero_add] at hd
  exact hd.symm.trans hz

theorem fieldT {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ) {m : ℕ}
    (B : Fin m → Mat k n) (Y : Mat k n) (hy : Y ∈ alg H) :
    ∃ w : TX n m → MvPolynomial (TX n m) k,
      (∀ i, eval (tup B) (w i) = (Y * B i.1 - B i.1 * Y) i.2.1 i.2.2) ∧
      ∀ x ∈ orb H B, Tang (orb H B) x (fun i => eval x (w i)) := by
  let w : TX n m → MvPolynomial (TX n m) k := fun i =>
    (∑ j, C (Y i.2.1 j) * X (i.1,j,i.2.2)) - ∑ j, X (i.1,i.2.1,j) * C (Y j i.2.2)
  have he (A : Fin m → Mat k n) :
      (fun i => eval (tup A) (w i)) = tup (fun i => Y * A i - A i * Y) := by
    funext i
    simp [w, tup, Matrix.mul_apply]
  refine ⟨w, fun i => congrFun (he B) i, ?_⟩
  rintro _ ⟨g,rfl⟩
  rw [he]
  exact ft_tan H B Y hy g

end ODesc
end

-- Source file BridgeReductiveOrbitDescent.lean by allezgavin, combined as described above.
theorem ODesc.descent : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    closedOrb ⊤ → closedOrb H) := by
  intro k _ _ _ n m M H val hH hr A conj ev cl closedOrb hh B hb
  have hc : ∀ g : (ODesc.Mat k n)ˣ, ODesc.Zcl (ODesc.pts H) (ODesc.mat g.val) → g ∈ H := by
    intro g hg
    apply hH
    intro p hp
    apply hg
    rintro _ ⟨u,rfl⟩
    exact hp u
  obtain ⟨g,hg⟩ := hh B (by
    intro p hp
    apply hb
    intro u
    exact hp ⟨u.val,Subgroup.mem_top _⟩)
  subst B
  let a := fun i => (A i).val.val
  let b := ODesc.conjT g.val a
  have hcl : ODesc.Zcl (ODesc.orb H a) (ODesc.tup b) := by
    intro p hp
    apply hb
    intro u
    exact hp _ ⟨u,rfl⟩
  have hv := ODesc.reduceT H hc hr A g.val hcl
  have hloc := ODesc.germ (ODesc.orb H a) (ODesc.orb H b) (ODesc.tup b) (ODesc.selfMem H b) hcl (by
    intro v ht
    obtain ⟨Y,hy,he⟩ := hv v ht
    obtain ⟨w,hw,hw'⟩ := ODesc.fieldT H b Y hy
    exact ⟨w,fun i => (hw i).trans (he i).symm, hw'⟩)
  obtain ⟨u,hu⟩ := ODesc.meet H hc a b hcl hloc
  exact ⟨u,ODesc.tupInj hu⟩
