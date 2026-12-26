import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Arrows

/- Products, finiteness and the distinguished index in openai/math
   RankCircuits.NSA.{Internal,Sequences,Horizon},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u
variable {A B : Obj.{0}} {j : Stage} {α β : Sample → Type}

theorem Rep.prod (ha : Rep j A α) (hb : Rep j B β) :
    Rep j (ProdObj A B) (fun k => α k × β k) := by
  apply rep_obj.mpr
  rw [ProdObj, obj₂, Obj.token_ofToken, rep_obj.mp ha, rep_obj.mp hb]
  rfl

private def pairD (x y : D.{0}) : D.{0} := ⟨x.type × y.type, (x.val, y.val)⟩

def ipair (x : A) (y : B) : ProdObj A B :=
  fromPayload _ (G.map₂ pairD (payload x) (payload y)) (by
    rw [ProdObj, obj₂, Obj.token_ofToken, ← tok_payload x, ← tok_payload y]
    obtain ⟨s, a, b, ha, hb⟩ := pair_surj (payload x) (payload y)
    rw [← ha, ← hb]
    rfl)

theorem Rep.pair {x : A} {y : B} {a : ∀ k, α k} {b : ∀ k, β k}
    (hx : Rep j x a) (hy : Rep j y b) :
    Rep j (ipair x y) (fun k => (a k, b k)) := by
  unfold Rep ipair
  rw [payload_fromPayload, show payload x = pay j a from hx, show payload y = pay j b from hy]
  rfl

private theorem ipair_bijective (A B : Obj.{0}) :
    Function.Bijective (fun z : A × B => ipair z.1 z.2) := by
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy A B
  constructor
  · rintro ⟨x,y⟩ ⟨w,z⟩ e
    obtain ⟨r, xv, hx⟩ := ha.exists_rep x
    obtain ⟨t, yv, hy⟩ := (hb.reidx r).exists_rep y
    obtain ⟨q, wv, hw⟩ := ((ha.reidx r).reidx t).exists_rep w
    obtain ⟨p, zv, hz⟩ := (((hb.reidx r).reidx t).reidx q).exists_rep z
    have h1 := ((hx.reidx t).reidx q).reidx p
    have h2 := (hy.reidx q).reidx p
    have h3 := hw.reidx p
    have eq := ((h1.pair h2).eq_iff (h3.pair hz)).mp e
    exact Prod.ext ((h1.eq_iff h3).mpr (eq.mono fun _ hk => congrArg Prod.fst hk))
      ((h2.eq_iff hz).mpr (eq.mono fun _ hk => congrArg Prod.snd hk))
  · intro z
    obtain ⟨r, zv, hz⟩ := (ha.prod hb).exists_rep z
    obtain ⟨x, hx⟩ := (ha.reidx r).exists_represented (fun k => (zv k).1)
    obtain ⟨y, hy⟩ := (hb.reidx r).exists_represented (fun k => (zv k).2)
    exact ⟨(x,y), (hx.pair hy).unique hz⟩

def prodEquiv : (A × B) ≃ (ProdObj A B).El :=
  Equiv.ofBijective _ (ipair_bijective A B)

def ifst (z : ProdObj A B) : A := (prodEquiv.symm z).1
def isnd (z : ProdObj A B) : B := (prodEquiv.symm z).2

@[simp] theorem ifst_ipair (x : A) (y : B) : ifst (ipair x y) = x :=
  congrArg Prod.fst (prodEquiv.symm_apply_apply (x,y))

@[simp] theorem isnd_ipair (x : A) (y : B) : isnd (ipair x y) = y :=
  congrArg Prod.snd (prodEquiv.symm_apply_apply (x,y))

@[simp] theorem ipair_eta (z : ProdObj A B) : ipair (ifst z) (isnd z) = z :=
  prodEquiv.apply_symm_apply z

theorem Rep.finite (ha : Rep j A α) : Transfer.Tr j (IsHFinite A) (fun k => Finite (α k)) := by
  have h := rep_truth (rep_germ j (fun k => Finite (α k)))
  unfold Transfer.Tr Truth germ at h
  rw [Equiv.apply_symm_apply] at h
  unfold Transfer.Tr IsHFinite
  rw [rep_obj.mp ha]
  exact h

theorem Rep.card (ha : Rep j A α) : Rep j (hcard A) (fun k => Nat.card (α k)) := by
  apply rep_hy.mpr
  rw [hcard, Equiv.apply_symm_apply, rep_obj.mp ha]
  rfl

instance (a : Type) [Finite a] : HFinite (fixed a) :=
  ⟨(Rep.finite (rep_std .first a)).mpr (Filter.Eventually.of_forall fun _ => inferInstance)⟩

instance [a : HFinite A] [b : HFinite B] : HFinite (ProdObj A B) := by
  obtain ⟨s, α, β, ha, hb⟩ := pair_rep_hy A B
  refine ⟨(ha.prod hb).finite.mpr (((ha.finite.mp a.out).and (hb.finite.mp b.out)).mono ?_)⟩
  rintro k ⟨h₁,h₂⟩
  infer_instance

instance [a : HFinite A] [b : HFinite B] : HFinite (Arr A B) := by
  obtain ⟨s, α, β, ha, hb⟩ := pair_rep_hy A B
  refine ⟨(ha.arr hb).finite.mpr (((ha.finite.mp a.out).and (hb.finite.mp b.out)).mono ?_)⟩
  rintro k ⟨h₁,h₂⟩
  infer_instance

theorem Rep.fin {n : Hy ℕ} {v : Sample → ℕ} (hn : Rep j n v) :
    Rep j (HFin n) (fun k => Fin (v k)) := by
  apply rep_obj.mpr
  rw [HFin, Obj.token_ofToken, rep_hy.mp hn]
  rfl

instance (n : Hy ℕ) : HFinite (HFin n) := by
  obtain ⟨s,v,h⟩ := exists_rep_hy n
  exact ⟨h.fin.finite.mpr (Filter.Eventually.of_forall fun _ => inferInstance)⟩

@[simp] theorem hcard_hFin (n : Hy ℕ) : hcard (HFin n) = n := by
  obtain ⟨s,v,h⟩ := exists_rep_hy n
  exact (h.fin.card.eq_iff h).mpr (Filter.Eventually.of_forall fun _ => by simp)

instance (a : Type u) [Nonempty a] : Nonempty (Hy a) :=
  ⟨std (Classical.choice (inferInstance : Nonempty a))⟩

def itransport (A B : Obj.{u}) (h : A = B) (x : A) : B := h ▸ x

theorem itransport_eq (A B : Obj.{u}) (h : A = B) (x : A) :
    itransport A B h x = (h ▸ x : B) := rfl

open Classical in
def icond {I : Obj.{u}} (p : Hy Prop) (x y : I) : I :=
  if Truth p then x else y

theorem ite_internal {I : Obj.{u}} (p : Prop) [Decidable p] (x y : I) :
    (if p then x else y) = icond (truthData p) x y := by
  by_cases h : p <;> simp [icond, truthData, h]

end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaInitialV2.W1
open Filter Conjectures.Bsd.ShaAvArenaV2.ShelfModel

def atIndex (p : ℕ → Prop) (n : Hy ℕ) : Prop :=
  Conjectures.Bsd.ShaAvArenaV2.NSA.hyPred p n

theorem atIndex_idx (p : ℕ → Prop) : atIndex p idx ↔ ∀ᶠ i in full, p i.idx :=
  Conjectures.Bsd.ShaAvArenaV2.NSA.hyPred_iff (j := .first) (x := Sample.idx) p

end Conjectures.Bsd.ShaInitialV2.W1
