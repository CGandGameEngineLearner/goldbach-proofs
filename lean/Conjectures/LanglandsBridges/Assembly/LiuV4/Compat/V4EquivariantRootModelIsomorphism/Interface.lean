-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.Interface in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob c1bb5e22d2b98a59ab38026e493beb98734aa13b.
-- Import paths point to the compatible assembly copies.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions

noncomputable section
namespace PinEquivariant
open Orbit4 PinnedJet PinBundle MvPolynomial
variable {k Γ : Type} [Field k] [Group Γ] {n r : ℕ}
variable {G : Subgroup (Sq k n)ˣ} {w : Fin n → Xr r} {D : Finset (Xr r × Xr r)}
    {h : Xr r} {α : Γ →* LAut r} {σ : Γ →* Equiv.Perm (Fin n)}

def act (s : Equiv.Perm (Fin n)) (x : Sq k n) : Sq k n :=
  Matrix.of fun i j => x (s⁻¹ i) (s⁻¹ j)

omit [Field k] in
theorem act_mul (s t : Equiv.Perm (Fin n)) (A : Sq k n) :
    act (s*t) A = act s (act t A) := by
  ext i j
  simp only [act, Matrix.of_apply, mul_inv_rev, Equiv.Perm.mul_apply]

def reunit (s : Equiv.Perm (Fin n)) : (Sq k n)ˣ →* (Sq k n)ˣ :=
  Units.map (Matrix.reindexRingEquiv k s).toRingHom.toMonoidHom

theorem reunit_mem (s : Equiv.Perm (Fin n))
    (hn : ∀ x ∈ G, ∃ y ∈ G, y.val = act s x.val)
    {x : (Sq k n)ˣ} (hx : x ∈ G) : reunit s x ∈ G := by
  obtain ⟨y,hy,he⟩ := hn x hx
  have eq : y = reunit s x := Units.ext he
  exact eq ▸ hy

def reentry (s : Equiv.Perm (Fin n)) (j : Idx n) : MP k n :=
  X (cut (fun i => s⁻¹ i) j)

theorem eval_entry (s : Equiv.Perm (Fin n)) (x : (Sq k n)ˣ) (j : Idx n) :
    eval (point x) (reentry s j) = point (reunit s x) j := by
  rw [reentry, eval_X]
  rfl

theorem jet_entry (s : Equiv.Perm (Fin n)) (A : Sq k n) (j : Idx n) :
    jet (base k n) (dir A) (reentry s j) = dir (act s A) j := by
  rw [reentry, jet_X]
  rfl

theorem pin_act {B : LAut r} {s : Equiv.Perm (Fin n)}
    (hw : ∀ i, w (s i) = B (w i))
    (hn : ∀ x ∈ G, ∃ y ∈ G, y.val = act s x.val)
    {x : Xr r} {A : Sq k n} (ha : pinning G w x A) :
    pinning G w (B x) (act s A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    apply ha.1
    have he : (Matrix.reindexRingEquiv k s) A = 0 := hz
    exact (map_eq_zero_iff _ (Matrix.reindexRingEquiv k s).injective).mp he
  · intro i j hij
    have hi (q : Fin n) : s (s⁻¹ q) = q := s.apply_symm_apply q
    have he := ha.2.1 (s⁻¹ i) (s⁻¹ j) hij
    rw [← he,map_sub,← hw,← hw,hi,hi]
  · intro f hf
    have he := ha.2.2 (bind₁ (reentry s) f) (by
      intro m hm
      rw [Orbit4.eval_bind]
      simp only [eval_entry]
      exact hf _ (reunit_mem s hn hm))
    have hb : (fun j => eval (base k n) (reentry s j)) = base k n := by
      funext j
      unfold base
      rw [eval_entry,map_one]
    rw [Orbit4.jet_bind,hb] at he
    simpa only [jet_entry] using he

theorem realize_perm {B : LAut r} {s : Equiv.Perm (Fin n)}
    {Δ : Finset (Xr r)} {P : Xr r → Sq k n}
    (hw : ∀ i, w (s i) = B (w i))
    (hn : ∀ x ∈ G, ∃ y ∈ G, y.val = act s x.val)
    (hp : ∀ x ∈ Δ, act s (P x) = P (B x)) :
    ∃ e : G →* G, (∀ x : G, (e x).val.val = act s x.val.val) ∧
      PinOpen.Realizes w Δ P B e := by
  let e := ((reunit s).comp G.subtype).codRestrict G (fun x => reunit_mem s hn x.property)
  refine ⟨e,fun _ => rfl,?_,reentry s,fun x j => eval_entry s x.val j,?_⟩
  · intro m t hm
    change act s m.val.val = _
    rw [hm]
    have hb (i : Fin n) : B⁻¹ (w i) = w (s⁻¹ i) := by
      have eq := hw (s⁻¹ i)
      rw [show s (s⁻¹ i) = i from s.apply_symm_apply i] at eq
      exact (congrArg B.symm eq).trans (B.symm_apply_apply _)
    ext i j
    simp only [act,tor,Matrix.of_apply,Matrix.diagonal_apply,hb,(s⁻¹).injective.eq_iff]
  · intro x hx j
    rw [jet_entry,hp x hx]

theorem exists_data [IsAlgClosed k] (hg : Model G w D) {x : Xr r} {A : Sq k n}
    (hx : x ≠ 0) (ha : pinning G w x A) : ∃ b, (x,b) ∈ D := by
  obtain ⟨T,ht⟩ := PinLines.torus hg
  obtain ⟨hn,hY,hwy⟩ := (PinLines.pin_iff ht).mp ha
  exact (PinHeight.mem_root hg ht).mp (PinLines.positive (PinLines.geom hg) hx ⟨A,hY,hn,hwy⟩)

def pos (D : Finset (Xr r × Xr r)) (h : Xr r) :=
  D.filter fun d => 0 < PinCheck.dot d.1 h

theorem dot_sub (a b t : Xr r) :
    PinCheck.dot (a-b) t = PinCheck.dot a t - PinCheck.dot b t := by
  simp only [PinCheck.dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem positive_act [IsAlgClosed k] (hg : Model G w D)
    {B : LAut r} {s : Equiv.Perm (Fin n)}
    (hw : ∀ i, w (s i) = B (w i))
    (hh : ∀ i, PinCheck.dot (w (s i)) h = PinCheck.dot (w i) h)
    (hn : ∀ x ∈ G, ∃ y ∈ G, y.val = act s x.val)
    {x b : Xr r} (hx : (x,b) ∈ pos D h) : ∃ c, (B x,c) ∈ pos D h := by
  obtain ⟨hd,hpos⟩ := Finset.mem_filter.mp hx
  obtain ⟨⟨hne,A,hA⟩,_⟩ := (hg.2.2.2.2.2.2 x b).mp hd
  have hne' : B x ≠ 0 := (map_ne_zero_iff B B.injective).mpr hne
  obtain ⟨c,hc⟩ := exists_data hg hne' (pin_act hw hn hA)
  refine ⟨c,Finset.mem_filter.mpr ⟨hc,?_⟩⟩
  change 0 < PinCheck.dot (B x) h
  change 0 < PinCheck.dot x h at hpos
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! he
    exact hA.1 (by ext i j; exact he i j)
  rw [← hA.2.1 i j hij, map_sub, ← hw, ← hw, dot_sub, hh, hh, ← dot_sub, hA.2.1 i j hij]
  exact hpos

def simples (D : Finset (Xr r × Xr r)) (h : Xr r) :=
  (PinHeight.chosen D h).image Prod.fst

theorem simple_iff {x : Xr r} :
    x ∈ simples D h ↔ (∃ b, (x,b) ∈ pos D h) ∧
      ∀ a ∈ pos D h, ∀ b ∈ pos D h, x ≠ a.1 + b.1 := by
  constructor
  · intro hx
    obtain ⟨⟨x,b⟩,he,rfl⟩ := Finset.mem_image.mp hx
    simp only [PinHeight.chosen,Finset.mem_filter] at he
    exact ⟨⟨b,Finset.mem_filter.mpr he.1⟩,by simpa only [pos,Finset.mem_filter] using he.2⟩
  · rintro ⟨⟨b,hb⟩,hmin⟩
    refine Finset.mem_image.mpr ⟨(x,b),?_,rfl⟩
    simp only [PinHeight.chosen,Finset.mem_filter]
    exact ⟨Finset.mem_filter.mp hb,by simpa only [pos,Finset.mem_filter] using hmin⟩

theorem simple_act [IsAlgClosed k] (hg : Model G w D)
    (hw : ∀ g i, w (σ g i) = α g (w i))
    (hh : ∀ g i, PinCheck.dot (w (σ g i)) h = PinCheck.dot (w i) h)
    (hn : ∀ g, ∀ x ∈ G, ∃ y ∈ G, y.val = act (σ g) x.val)
    (g : Γ) (x : Xr r) (hx : x ∈ simples D h) : α g x ∈ simples D h := by
  obtain ⟨⟨b,hb⟩,hm⟩ := simple_iff.mp hx
  refine simple_iff.mpr ⟨positive_act hg (hw g) (hh g) (hn g) hb,?_⟩
  rintro ⟨u,s⟩ hu ⟨v,t⟩ hv eq
  obtain ⟨c,hc⟩ := positive_act hg (hw g⁻¹) (hh g⁻¹) (hn g⁻¹) hu
  obtain ⟨d,hd⟩ := positive_act hg (hw g⁻¹) (hh g⁻¹) (hn g⁻¹) hv
  apply hm _ hc _ hd
  change x = α g⁻¹ u + α g⁻¹ v
  change α g x = u+v at eq
  rw [← map_add, ← eq, map_inv]
  exact ((α g).symm_apply_apply x).symm

/-- Choose one representative on every orbit, and a transporter out of it. -/
theorem section_transport (α : Γ →* LAut r) :
    ∃ (rep : Xr r → Xr r) (f : Xr r → Γ),
      (∀ g x, rep (α g x) = rep x) ∧ ∀ x, α (f x) (rep x) = x := by
  classical
  let orb := fun x : Xr r => Set.range (fun g => α g x)
  let pick := fun S : Set (Xr r) => if hs : S.Nonempty then hs.choose else 0
  let rep := fun x => pick (orb x)
  have mem (x) : rep x ∈ orb x := by
    have hne : (orb x).Nonempty := ⟨α 1 x,1,rfl⟩
    simp only [rep,pick,dite_eq_left hne]
    exact hne.choose_spec
  have tr (x) : ∃ g, α g (rep x) = x := by
    obtain ⟨g,hg⟩ := mem x
    refine ⟨g⁻¹,?_⟩
    rw [← hg,map_inv]
    exact (α g).symm_apply_apply x
  choose f hf using tr
  refine ⟨rep,f,?_,hf⟩
  intro g x
  apply congrArg pick
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u*g,congrArg (fun y : LAut r => y x) (map_mul α u g)⟩
  · rintro ⟨u,rfl⟩
    refine ⟨u*g⁻¹,?_⟩
    change α (u*g⁻¹) (α g x) = α u x
    rw [map_mul,map_inv]
    exact congrArg (α u) ((α g).symm_apply_apply x)

omit [Field k] in
theorem equivariance_of_stabilizer (α : Γ →* LAut r) (σ : Γ →* Equiv.Perm (Fin n))
    (Δ : Finset (Xr r)) (Q : Xr r → Sq k n)
    (hd : ∀ g x, x ∈ Δ → α g x ∈ Δ)
    (hst : ∀ x ∈ Δ, ∀ g, α g x = x → act (σ g) (Q x) = Q x) :
    ∃ f : Xr r → Γ, ∃ rep : Xr r → Xr r,
      (∀ x, α (f x) (rep x) = x) ∧ (∀ x ∈ Δ, rep x ∈ Δ) ∧
      ∀ g x, x ∈ Δ → act (σ g) (act (σ (f x)) (Q (rep x))) =
        act (σ (f (α g x))) (Q (rep (α g x))) := by
  obtain ⟨rep,f,hrep,hf⟩ := section_transport α
  have hm (x) (hx : x ∈ Δ) : rep x ∈ Δ := by
    have hnear := hd (f x)⁻¹ x hx
    have e : α (f x)⁻¹ x = rep x := by
      apply (α (f x)).injective
      rw [hf,map_inv]
      exact (α (f x)).apply_symm_apply x
    exact e ▸ hnear
  refine ⟨f,rep,hf,hm,?_⟩
  intro g x hx
  rw [hrep,← act_mul,← map_mul]
  let a := f (α g x)
  let b := g*f x
  have hea : α a (rep x) = α g x := by
    have he := hf (α g x)
    rw [hrep] at he
    exact he
  have heb : α b (rep x) = α g x := by
    rw [show b = g*f x from rfl,map_mul]
    exact congrArg (α g) (hf x)
  have heq : α (a⁻¹ * b) (rep x) = rep x := by
    rw [map_mul,map_inv]
    change (α a).symm (α b (rep x)) = rep x
    rw [heb,← hea,LinearEquiv.symm_apply_apply]
  have hp := hst (rep x) (hm x hx) (a⁻¹*b) heq
  have eql := congrArg (act (σ a)) hp
  rw [← act_mul,← map_mul,mul_inv_cancel_left] at eql
  exact eql

theorem equivariant (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    (hg : Model G w D) (hint : PinnedJet.integral G)
    (α : Γ →* LAut r) (σ : Γ →* Equiv.Perm (Fin n))
    (_hreg : ∀ d ∈ D, PinCheck.dot d.1 h ≠ 0)
    (hw : ∀ g i, w (σ g i) = α g (w i))
    (hh : ∀ g i, PinCheck.dot (w (σ g i)) h = PinCheck.dot (w i) h)
    (hn : ∀ g, ∀ x ∈ G, ∃ y ∈ G, y.val = act (σ g) x.val)
    (hst : ∀ d ∈ PinHeight.chosen D h, ∀ t, pinning G w d.1 t →
      ∀ g, α g d.1 = d.1 → act (σ g) t = t) :
    let Δ := (PinHeight.chosen D h).image Prod.fst
    (∀ g x, x ∈ Δ → α g x ∈ Δ) ∧
    ∃ P : Xr r → Sq k n, (∀ x ∈ Δ, pinning G w x (P x)) ∧
      (∀ x ∈ Δ, ∀ i j, frobenius k p (P x i j) = P x i j) ∧
      ∀ g, ∃ e : G →* G, (∀ x : G, (e x).val.val = act (σ g) x.val.val) ∧
        PinOpen.Realizes w Δ P (α g) e := by
  classical
  let Δ := simples D h
  have hd : ∀ g x, x ∈ Δ → α g x ∈ Δ := simple_act hg hw hh hn
  have pick (x : Xr r) : ∃ t : Sq k n, x ∈ Δ →
      pinning G w x t ∧ ∀ i j, frobenius k p (t i j) = t i j := by
    by_cases hx : x ∈ Δ
    · obtain ⟨⟨b,hb⟩,_⟩ := simple_iff.mp hx
      obtain ⟨⟨_,hex⟩,_⟩ := (hg.2.2.2.2.2.2 x b).mp (Finset.mem_filter.mp hb).1
      obtain ⟨t,ht,hf⟩ := pin_invariant hint (frobeniusEquiv k p) hex
      exact ⟨t,fun _ => ⟨ht,hf⟩⟩
    · exact ⟨0, fun hmem => (hx hmem).elim⟩
  choose Q hQ using pick
  have stab (x) (hx : x ∈ Δ) (g : Γ) (he : α g x = x) : act (σ g) (Q x) = Q x := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact hst u hu _ (hQ _ hx).1 g he
  obtain ⟨f,rep,hf,mem,heq⟩ := equivariance_of_stabilizer α σ Δ Q hd stab
  let P := fun x => act (σ (f x)) (Q (rep x))
  refine ⟨hd,P,?_,?_,?_⟩
  · intro x hx
    have hp := pin_act (hw (f x)) (hn (f x)) (hQ _ (mem x hx)).1
    rw [hf] at hp
    exact hp
  · intro x hx i j
    exact (hQ _ (mem x hx)).2 ((σ (f x))⁻¹ i) ((σ (f x))⁻¹ j)
  · intro g
    exact realize_perm (hw g) (hn g) (heq g)

end PinEquivariant
end
