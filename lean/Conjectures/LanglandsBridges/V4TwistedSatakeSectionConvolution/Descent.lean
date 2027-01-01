import Mathlib
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Roots

/- Frobenius descent, filtered counting and matching the pinned dual parameters. -/

section
noncomputable section
namespace SatakeData.Descent
open LiuWeyl LiuWeyl.WG LiuWeyl.WY Matrix
variable {K E : Type} [Field K] [Field E] {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

lemma sem_add (σ : Equiv.Perm (Fin n)) (f : E →+* E) (x y : M E n) :
    sem σ f (x + y) = sem σ f x + sem σ f y := by
  ext i j
  exact map_add f (x (σ.symm i) (σ.symm j)) (y (σ.symm i) (σ.symm j))

lemma sem_smul (σ : Equiv.Perm (Fin n)) (f : E →+* E) (a : E) (x : M E n) :
    sem σ f (a • x) = f a • sem σ f x := by
  ext i j
  exact map_mul f a (x _ _)

lemma sem_comm (σ : Equiv.Perm (Fin n)) (ι : K →+* E) (f : K →+* K) (g : E →+* E)
    (hc : ∀ a, g (ι a) = ι (f a)) (x : M K n) :
    sem σ g (x.map ι) = (sem σ f x).map ι := by
  ext i j
  exact hc _

namespace Frame
variable (P : Frame K J n) (ι : K →+* E)

lemma enc_map (v : J → K) :
    P.encode ι (ι ∘ v) = (P.encode (RingHom.id K) v).map ι := by
  ext i j
  simp only [encode,fold,Matrix.of_apply,Matrix.map_apply,mulVec,dotProduct,
    map_sum,map_mul,Function.comp_apply,RingHom.id_apply]

lemma dec_map (x : M K n) :
    P.decode ι (x.map ι) = ι ∘ P.decode (RingHom.id K) x := by
  funext i
  simp only [decode,coords,Matrix.map_apply,mulVec,dotProduct,
    map_sum,map_mul,Function.comp_apply,RingHom.id_apply]

lemma fits_map (x : M K n) :
    P.fits ι (x.map ι) ↔ P.fits (RingHom.id K) x := by
  unfold fits
  rw [dec_map,enc_map]
  exact ⟨fun e => Matrix.ext fun i j =>
    ι.injective (congrArg (fun z : M E n => z i j) e), fun e => by rw [e]⟩

def Fixed (σ : Equiv.Perm (Fin n)) (f : K →+* K) :=
  ∀ (i j : Fin n) (a : J), f (P.b (σ.symm i,σ.symm j) a) = P.b (i,j) a

lemma equivariant {σ : Equiv.Perm (Fin n)} {f : K →+* K} (h : P.Fixed σ f)
    (g : E →+* E) (hc : ∀ a, g (ι a) = ι (f a)) (v : J → E) :
    sem σ g (P.encode ι v) = P.encode ι (g ∘ v) := by
  ext i j
  simp only [sem,encode,fold,Matrix.of_apply,Matrix.map_apply,mulVec,dotProduct,
    map_sum,map_mul,Function.comp_apply,hc,h i j]

theorem fixed_coordinates [IsAlgClosed K] (σ : Equiv.Perm (Fin n)) (f : K →+* K)
    {q : ℕ} (hq : 1 < q) (hf : ∀ z, f z = z ^ q)
    (closed : ∀ v, P.fits (RingHom.id K) (sem σ f (P.encode (RingHom.id K) v))) :
    ∃ Q : (Matrix J J K)ˣ, (P.changeBasis Q).Fixed σ f := by
  let ρ := RingHom.id K
  let F : (J → K) →+ (J → K) :=
    AddMonoidHom.mk' (fun v => P.decode ρ (sem σ f (P.encode ρ v))) (by
      intro v w
      rw [P.enc_add,sem_add,P.dec_add])
  have he (v : J → K) : P.encode ρ (F v) = sem σ f (P.encode ρ v) := closed v
  have hs (a : K) (v : J → K) : F (a • v) = a ^ q • F v := by
    apply P.inj ρ
    rw [he,enc_smul,sem_smul,enc_smul,he,hf]
  have hi : Function.Injective F := by
    intro a b e
    exact P.inj ρ (sem_inj σ f ((he a).symm.trans
      ((congrArg (P.encode ρ) e).trans (he b))))
  obtain ⟨Q,hQ⟩ := fixed_basis F hq hs hi
  refine ⟨Q,fun i j a => ?_⟩
  have h := he (Q.val.col a)
  rw [hQ] at h
  have e := congrArg (fun z : M K n => z i j) h.symm
  simpa only [sem,changeBasis,encode,fold,Matrix.of_apply,Matrix.mul_apply,Matrix.map_apply,
    mulVec,dotProduct,Matrix.col_apply,ρ,RingHom.id_apply] using e

end Frame
end SatakeData.Descent
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN
namespace Descent
variable {K E : Type} [Field K] [Field E] {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {m : ℤ} {v : Fin n → ℤ} {S : Set (MvPolynomial (Bi n) ℤ)}
    {P : Frame K J n} {ι : K →+* E} {σ : Equiv.Perm (Fin n)}

lemma sem_high (hv : ∀ i, v (σ i) = v i) (g : E →+* E) {x : (M E n)ˣ}
    (hx : High v m (x.val - 1)) : High v m ((twistMap σ g x).val - 1) := by
  intro i j e
  have hv' (a : Fin n) : v (σ.symm a) = v a :=
    (hv _).symm.trans (by rw [Equiv.apply_symm_apply])
  have hz := hx (σ.symm i) (σ.symm j) (by rw [hv',hv']; exact e)
  rw [Matrix.sub_apply,sub_eq_zero] at hz
  rw [Matrix.sub_apply,sub_eq_zero,twist_entry,hz]
  simp [Matrix.one_apply]

lemma sem_piece (hv : ∀ i, v (σ i) = v i) (g : E →+* E) (x : (M E n)ˣ) :
    piece v m (twistMap σ g x).val = sem σ g (piece v m x.val) := by
  have hv' (a : Fin n) : v (σ.symm a) = v a :=
    (hv _).symm.trans (by rw [Equiv.apply_symm_apply])
  ext i j
  simp only [piece,sem,Matrix.of_apply,twist_entry,hv',apply_ite g,map_zero]

def Realizes (P : Frame K J n) (ι : K →+* E) (S : Set (MvPolynomial (Bi n) ℤ))
    (v : Fin n → ℤ) (m : ℤ) :=
  (∀ x : (M E n)ˣ, ICv.good S x → High v m (x.val-1) → P.fits ι (piece v m x.val)) ∧
  ∀ A O : Subring E, (∀ z, ι z ∈ A) → (∀ z, ι z ∈ O) →
    ∀ t : J → E, (∀ i, t i ∈ A) →
    ∃ x : (M E n)ˣ, ICv.good S x ∧ High v m (x.val-1) ∧ piece v m x.val = P.encode ι t ∧
      (∀ i j, x.val i j ∈ A) ∧ ((∀ i, t i ∈ O) → ∀ i j, x.val i j ∈ O)

lemma Realizes.replace (h : Realizes P ι S v m) (Q : (Matrix J J K)ˣ) :
    Realizes (P.changeBasis Q) ι S v m := by
  let W := P.changeBasis Q
  refine ⟨fun x hx hu => (P.change_fits ι Q _).mpr (h.1 x hx hu),?_⟩
  intro A O hA hO t ha
  let u := P.decode ι (W.encode ι t)
  have hu : P.encode ι u = W.encode ι t :=
    (P.change_fits ι Q _).mp (W.fits_encode ι t)
  have mem (R : Subring E) (hr : ∀ z, ι z ∈ R) (ht : ∀ i, t i ∈ R) : ∀ j, u j ∈ R :=
    P.dec_mem ι R hr (W.enc_mem ι R hr ht)
  obtain ⟨x,hx,hh,he,hxa,hxo⟩ := h.2 A O hA hO u (mem A hA ha)
  exact ⟨x,hx,hh,he.trans hu,hxa,fun ht => hxo (mem O hO ht)⟩

lemma Realizes.adapt [IsAlgClosed K] (h : Realizes P ι S v m)
    (hv : ∀ i, v (σ i) = v i)
    (f : K →+* K) (g : E →+* E) {q : ℕ} (hq : 1 < q)
    (hf : ∀ z, f z = z ^ q) (hc : ∀ z, g (ι z) = ι (f z))
    (hs : ∀ x, ICv.good S x → ICv.good S (twistMap σ g x)) :
    ∃ Q : (Matrix J J K)ˣ, (P.changeBasis Q).Fixed σ f := by
  apply P.fixed_coordinates σ f hq hf
  intro a
  obtain ⟨x,hx,hh,he,_⟩ := h.2 ⊤ ⊤ (fun _ => trivial) (fun _ => trivial)
    (ι ∘ a) (fun _ => trivial)
  have en := h.1 _ (hs x hx) (sem_high hv g hh)
  rw [sem_piece hv,he,P.enc_map,sem_comm σ ι f g hc,P.fits_map] at en
  exact en

end Descent
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN
variable {E : Type} [Field E] {n : ℕ} {m l : ℤ} {v : Fin n → ℤ}
    {x y : (M E n)ˣ}

lemma p_lower {X : M E n} (h : High v m (X-1)) (hle : l ≤ m) :
    High v l (X-1) := fun _ _ he => h _ _ (lt_of_lt_of_le he hle)

lemma piece_one_sub {X : M E n} (hm : 0 < m) :
    piece v m (X-1) = piece v m X := by
  ext i j
  simp only [piece,Matrix.of_apply,Matrix.sub_apply]
  split
  · next e =>
      rw [Matrix.one_apply_ne (fun h => by rw [h] at e;omega),sub_zero]
  · rfl

lemma next_iff {X : M E n} (hm : 0 < m) :
    High v (m+1) (X-1) ↔ High v m (X-1) ∧ piece v m X = 0 := by
  rw [←piece_one_sub (v:=v) hm]
  constructor
  · intro h
    refine ⟨p_lower h (by omega),?_⟩
    ext i j
    rw [piece,Matrix.of_apply,Matrix.zero_apply]
    split
    · next he => exact h i j (by omega)
    · rfl
  rintro ⟨hh,he⟩ i j hij
  by_cases e : v i - v j = m
  · have et := congrArg (fun t : M E n => t i j) he
    simpa only [piece,Matrix.of_apply,if_pos e,Matrix.zero_apply] using et
  exact hh i j (by omega)

lemma level_bound (v : Fin n → ℤ) : ∃ N : ℤ, ∀ i j, v i - v j < N := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun ij : Fin n × Fin n => v ij.1 - v ij.2)).bddAbove
  refine ⟨a+1,fun i j => ?_⟩
  have h : v i - v j ≤ a := ha (Set.mem_range_self (i,j))
  omega

lemma level_trivial (hb : ∀ i j, v i - v j < m)
    (hx : High v m (x.val-1)) : x = 1 := by
  apply Units.ext
  exact sub_eq_zero.mp (Matrix.ext fun i j => hx i j (hb i j))

namespace Descent
variable {S : Set (MvPolynomial (Bi n) ℤ)} {R : Subring E}
    {H : Subgroup (M E n)ˣ} {σ : Equiv.Perm (Fin n)} {g : E →+* E}

structure Layer (H : Subgroup (M E n)ˣ) (R : Subring E)
    (v : Fin n → ℤ) (m : ℤ) (x : (M E n)ˣ) : Prop where
  mem : x ∈ H
  high : High v m (x.val - 1)
  entry : ∀ i j, x.val i j ∈ R

namespace Layer

lemma one (H : Subgroup (M E n)ˣ) (R : Subring E) (v : Fin n → ℤ) (hm : 0 < m) :
    Layer H R v m 1 := ⟨H.one_mem,(level_one v hm).1,mat_one_mem R⟩

lemma lower (hx : Layer H R v m x) (hl : l ≤ m) :
    Layer H R v l x := ⟨hx.mem,p_lower hx.high hl,hx.entry⟩

lemma next (hx : Layer H R v m x) (hm : 0 < m) (he : piece v m x.val = 0) :
    Layer H R v (m+1) x := ⟨hx.mem,(next_iff hm).mpr ⟨hx.high,he⟩,hx.entry⟩

lemma mul (hx : Layer H R v m x) (hy : Layer H R v m y) (hm : 0 < m) :
    Layer H R v m (x*y) := ⟨H.mul_mem hx.mem hy.mem,(level_mul hm hx.high hy.high).1,
      mat_mul_mem R hx.entry hy.entry⟩

lemma part_mul (hx : Layer H R v m x) (hy : Layer H R v m y) (hm : 0 < m) :
    piece v m (x*y).val = piece v m x.val + piece v m y.val := (level_mul hm hx.high hy.high).2

lemma inv (hx : Layer H R v m x) (hm : 0 < m) : Layer H R v m x⁻¹ :=
  ⟨H.inv_mem hx.mem,(level_inv hm hx.high).1,mat_inv_mem R hm hx.high hx.entry⟩

lemma part_inv (hx : Layer H R v m x) (hm : 0 < m) :
    piece v m (x⁻¹).val = -piece v m x.val := (level_inv hm hx.high).2

lemma twist (hx : Layer H R v m x) (hv : ∀ i, v (σ i) = v i)
    (hs : ∀ y ∈ H, twistMap σ g y ∈ H) (hr : ∀ a ∈ R, g a ∈ R) :
    Layer H R v m (twistMap σ g x) :=
  ⟨hs _ hx.mem,sem_high hv g hx.high,fun i j => hr _ (hx.entry _ _)⟩

end Layer
end Descent
end SatakeData
end
end

section
noncomputable section
namespace SatakeData.Descent
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN
variable {K E : Type} [Field K] [Field E] {n : ℕ} {m : ℤ}
    {R : Subring E} {v : Fin n → ℤ} {σ : Equiv.Perm (Fin n)} {g : E →+* E}
    {H : Subgroup (M E n)ˣ} {x : (M E n)ˣ}

structure Repair (H : Subgroup (M E n)ˣ) (R : Subring E)
    (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (g : E →+* E) : Prop where
  height : ∀ i, v (σ i) = v i
  stable : ∀ y ∈ H, twistMap σ g y ∈ H
  ring : ∀ a ∈ R, g a ∈ R
  solve : ∀ m : ℤ, 0 < m → ∀ z, Layer H R v m z →
    ∃ a, Layer H R v m a ∧ piece v m a.val =
      piece v m z.val + piece v m (twistMap σ g a).val

namespace Repair
variable (h : Repair H R v σ g)
include h

lemma lang (hm : 0 < m) (hx : Layer H R v m x) :
    ∃ a, Layer H R v m a ∧ x * twistMap σ g a = a := by
  obtain ⟨N,hN⟩ := level_bound v
  suffices ∀ d : ℕ, N ≤ m + d → ∃ a, Layer H R v m a ∧ x * twistMap σ g a = a from
    this (N-m).toNat (by omega)
  intro d
  induction d generalizing m x with
  | zero =>
    intro hle
    have he := level_trivial (fun i j => (hN i j).trans_le (by omega : N ≤ m)) hx.high
    exact ⟨1,Layer.one _ _ _ hm,by rw [he,map_one,mul_one]⟩
  | succ d ih =>
    intro hle
    obtain ⟨a,ha,e⟩ := h.solve m hm x hx
    have hi := ha.inv hm
    have hf := ha.twist h.height h.stable h.ring
    let z := a⁻¹ * (x * twistMap σ g a)
    have hz : Layer H R v (m+1) z := by
      apply (hi.mul (hx.mul hf hm) hm).next hm
      rw [hi.part_mul (hx.mul hf hm) hm,ha.part_inv hm,hx.part_mul hf hm,←e,neg_add_cancel]
    obtain ⟨b,hb,eb⟩ := ih (m:=m+1) (x:=z) (by omega) hz (by omega)
    refine ⟨a*b,ha.mul (hb.lower (by omega)) hm,?_⟩
    have eq := congrArg (fun t => a*t) eb
    change a * (a⁻¹ * (x * twistMap σ g a) * twistMap σ g b) = a*b at eq
    rw [←mul_assoc,mul_inv_cancel_left,mul_assoc] at eq
    rw [map_mul]
    exact eq

lemma fixed_lift (hm : 0 < m) (hx : Layer H R v m x)
    (he : sem σ g (piece v m x.val) = piece v m x.val) :
    ∃ y, Layer H R v m y ∧ twistMap σ g y = y ∧ piece v m y.val = piece v m x.val := by
  have hi := hx.inv hm
  have hf := hx.twist h.height h.stable h.ring
  have hz : Layer H R v (m+1) (x⁻¹ * twistMap σ g x) := by
    apply (hi.mul hf hm).next hm
    rw [hi.part_mul hf hm,hx.part_inv hm,sem_piece h.height,he,neg_add_cancel]
  obtain ⟨b,hb,eb⟩ := h.lang (by omega : 0 < m+1) hz
  have hb' := hb.lower (le_add_of_nonneg_right (show (0:ℤ) ≤ 1 by omega) : m ≤ m+1)
  refine ⟨x*b,hx.mul hb' hm,?_,?_⟩
  · rw [map_mul]
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at eb
    exact eb
  · rw [hx.part_mul hb' hm,((next_iff hm).mp hb.high).2,add_zero]

end Repair
end SatakeData.Descent
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN Descent
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {G : Subgroup (M B n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {b : Lattice r} {v : Fin n → ℤ} {σ : Equiv.Perm (Fin n)}
    {f : K →+* K} {ρ : K →+* E} {g : E →+* E}

def Frames (D : Finset (Lattice r × Lattice r)) (b : Lattice r) (v : Fin n → ℤ)
    (S : Set (MvPolynomial (Bi n) ℤ)) (σ : Equiv.Perm (Fin n)) (f : K →+* K) (ρ : K →+* E) :=
  ∀ m : ℤ, 0 < m → ∃ P : Frame K (HeightRoots D b m) n, P.Fixed σ f ∧ Realizes P ρ S v m

theorem model.fixed_frames [IsAlgClosed B] [IsAlgClosed K] (h : model G w D)
    (p : ℕ) [Fact p.Prime] [CharP B p]
    (hS : ∀ x, x ∈ G ↔ ICv.good S x)
    (ι : K →+* B) (j : B →+* E) (b : Lattice r) (σ : Equiv.Perm (Fin n))
    (hv : ∀ i, grade w b (σ i) = grade w b i)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (f : K →+* K) (F : B →+* B) {q : ℕ} (hq : 1 < q)
    (hf : ∀ z, f z = z ^ q) (hF : ∀ z, F z = z ^ q) :
    Frames D b (grade w b) S σ f (j.comp ι) := by
  intro m hm
  obtain ⟨P,hP⟩ := h.level_frame p S hS ι b hm
  have hp : Realizes P ι S (grade w b) m := hP B (RingHom.id B)
  have he : Realizes P (j.comp ι) S (grade w b) m := hP E j
  obtain ⟨Q,hQ⟩ := hp.adapt hv f F hq hf (fun z => by rw [hF,hf,map_pow])
    (fun x hx => (hS _).mp (twist_stable hS σ hs F x ((hS _).mpr hx)))
  exact ⟨P.changeBasis Q,hQ,he.replace Q⟩

structure RingData (ρ : K →+* E) (g : E →+* E) (R : Subring E) : Prop where
  const : ∀ z, ρ z ∈ R
  act : ∀ a ∈ R, g a ∈ R
  lang : ∀ x ∈ R, ∃ y ∈ R, y = x + g y

theorem Frames.repair {H : Subgroup (M E n)ˣ} {R : Subring E}
    (h : Frames D b v S σ f ρ) (hr : RingData ρ g R)
    (hS : ∀ x, x ∈ H ↔ ICv.good S x) (hv : ∀ i, v (σ i) = v i)
    (hs : ∀ y ∈ H, twistMap σ g y ∈ H)
    (hc : ∀ z, g (ρ z) = ρ (f z)) : Repair H R v σ g := by
  refine ⟨hv,hs,hr.act,?_⟩
  intro m hm z hz
  obtain ⟨P,hP,he⟩ := h m hm
  have fit := he.1 z ((hS _).mp hz.mem) hz.high
  let x := P.decode ρ (piece v m z.val)
  have mem : ∀ i, x i ∈ R := P.dec_mem ρ R hr.const (by
    intro i j
    rw [piece,Matrix.of_apply]
    split
    · exact hz.entry _ _
    · exact R.zero_mem)
  choose y hy ey using fun i => hr.lang (x i) (mem i)
  obtain ⟨a,ha,hh,ea,hm',_⟩ := he.2 R R hr.const hr.const y hy
  refine ⟨a,⟨(hS _).mpr ha,hh,hm'⟩,?_⟩
  have eq : y = x + g ∘ y := funext ey
  rw [sem_piece hv,ea,P.equivariant ρ hP g hc]
  calc
    P.encode ρ y = P.encode ρ (x + g ∘ y) := congrArg (P.encode ρ) eq
    _ = _ := by rw [P.enc_add,show P.encode ρ x = _ from fit]

end SatakeData
end
end

section
noncomputable section
namespace SatakeCount
open Set
open scoped Classical
variable {X Y Z : Type}

def slice (s : Set X) (f : X → Z) (z : Z) : Set X := {x ∈ s | f x = z}

structure Mass (s : Set X) (r : ℝ) : Prop where
  small : s.Finite
  card : (s.ncard : ℝ) = r

lemma Mass.empty {s : Set X} (h : Mass s 0) : s = ∅ :=
  (ncard_eq_zero h.small).mp (by exact_mod_cast h.card)

lemma Mass.by_image {s : Set X} {t : Set Y} {r : ℝ}
    (f : X → Y) (hf : Set.InjOn f s) (he : f '' s = t) : Mass s r ↔ Mass t r := by
  subst t
  have e : s.ncard = (f '' s).ncard := by
    apply ncard_congr (fun x _ => f x) (fun _ h => mem_image_of_mem _ h)
    · exact fun _ _ ha hb h => hf ha hb h
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  exact ⟨fun h => ⟨h.small.image _,e ▸ h.card⟩,
    fun h => ⟨(finite_image_iff hf).mp h.small,e.symm ▸ h.card⟩⟩

lemma slice_sum {s : Set X} (hs : s.Finite) (f : X → Z)
    {w : Finset Z} (hw : ∀ x ∈ s, f x ∈ w) :
    (s.ncard : ℝ) = ∑ z ∈ w, ((slice s f z).ncard : ℝ) := by
  classical
  have e (z : Z) : slice s f z = ↑(hs.toFinset.filter (fun x => f x = z)) := by
    ext x
    simp [slice]
  simp only [e,ncard_coe_finset,ncard_eq_toFinset_card s hs]
  rw [Finset.card_eq_sum_card_fiberwise (s:=hs.toFinset) (t:=w)
    (f:=f) (fun x hx => hw x (hs.mem_toFinset.mp hx)),Nat.cast_sum]

lemma compare {s : Set X} {t : Set Y} (ht : t.Finite) (f : X → Z) (g : Y → Z) (r : ℝ)
    (h : ∀ z, Mass (slice s f z) (r * (slice t g z).ncard)) :
    Mass s (r * t.ncard) := by
  classical
  have sub : f '' s ⊆ g '' t := by
    rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    have e : slice t g (f x) = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun y hy => hn ⟨y,hy.1,hy.2⟩)
    have z := h (f x)
    rw [e,ncard_empty,Nat.cast_zero,mul_zero] at z
    exact notMem_empty x (z.empty ▸ (show x ∈ slice s f (f x) from ⟨hx,rfl⟩))
  have hs := Finite.of_finite_fibers f ((ht.image g).subset sub)
    (fun z _ => (h z).small)
  let w := (ht.image g).toFinset
  have hwt (y : Y) (hy : y ∈ t) : g y ∈ w :=
    (ht.image g).mem_toFinset.mpr (mem_image_of_mem _ hy)
  have hws (x : X) (hx : x ∈ s) : f x ∈ w :=
    (ht.image g).mem_toFinset.mpr (sub (mem_image_of_mem _ hx))
  refine ⟨hs,?_⟩
  rw [slice_sum hs f hws,slice_sum ht g hwt,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => (h z).card

def Degree (f : X → Z) (m : ℝ) := ∀ z : Z, Mass (f ⁻¹' {z}) m

def incidence (s : Set X) (f : X → Z) (p : Y → Z) : Set (X × Y) :=
  {a | a.1 ∈ s ∧ f a.1 = p a.2}

lemma incidence_left (s : Set X) (f : X → Z) (p : Y → Z) (x : X) (m : ℝ) :
    Mass (slice (incidence s f p) Prod.fst x) m ↔
      Mass (if x ∈ s then p ⁻¹' {f x} else ∅) m := by
  classical
  refine Mass.by_image Prod.snd ?_ ?_
  · intro a ha b hb e
    exact Prod.ext (ha.2.trans hb.2.symm) e
  · ext y
    constructor
    · rintro ⟨⟨a,b⟩,⟨⟨ha,he⟩,rfl⟩,rfl⟩
      simp only [if_pos ha,mem_preimage,mem_singleton_iff]
      exact he.symm
    · intro hy
      split at hy
      · next hx => exact ⟨(x,y),⟨⟨hx,Eq.symm hy⟩,rfl⟩,rfl⟩
      · exact (notMem_empty _ hy).elim

lemma incidence_right (s : Set X) (f : X → Z) (p : Y → Z) (y : Y) (m : ℝ) :
    Mass (slice (incidence s f p) Prod.snd y) m ↔ Mass (slice s f (p y)) m := by
  refine Mass.by_image Prod.fst (fun a ha b hb e => Prod.ext e (ha.2.trans hb.2.symm)) ?_
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨ha,he⟩,rfl⟩,rfl⟩
    exact ⟨ha,he⟩
  · rintro ⟨hx,he⟩
    exact ⟨(x,y),⟨⟨hx,he⟩,rfl⟩,rfl⟩

end SatakeCount
end
end

section
noncomputable section
namespace SatakeCount
open Set
open scoped Classical
variable {X Y Z W : Type}

lemma incidence_mass {s : Set X} (hs : s.Finite) (f : X → Z)
    {p : Y → Z} {m : ℝ} (hp : Degree p m) :
    Mass (incidence s f p) (m * s.ncard) := by
  refine compare hs Prod.fst id m ?_
  intro x
  apply (incidence_left s f p x _).mpr
  by_cases hx : x ∈ s
  · have e : slice s id x = {x} := by
      ext y
      simp [slice]
      exact fun h => h ▸ hx
    rw [e,ncard_singleton,Nat.cast_one,mul_one,if_pos hx]
    exact hp _
  · have e : slice s id x = ∅ := by
      ext y
      simp [slice]
      exact fun hy h => hx (h ▸ hy)
    rw [if_neg hx,e,ncard_empty,Nat.cast_zero,mul_zero]
    exact ⟨finite_empty,by simp⟩

lemma incidence_finite {s : Set X} (f : X → Z) {p : Y → Z} {m : ℝ}
    (hp : Degree p m) (hm : m ≠ 0) (hs : (incidence s f p).Finite) : s.Finite := by
  apply (hs.image Prod.fst).subset
  intro x hx
  have hn : (p ⁻¹' {f x}).Nonempty := by
    by_contra hn
    have hh := (hp (f x)).card
    rw [not_nonempty_iff_eq_empty.mp hn,ncard_empty,Nat.cast_zero] at hh
    exact hm hh.symm
  obtain ⟨y,hy⟩ := hn
  exact ⟨(x,y),⟨hx,Eq.symm hy⟩,rfl⟩

theorem compare_marks {s : Set X} {t : Set Y} (ht : t.Finite)
    (f : X → Z) (g : Y → Z) {p q : W → Z} {m n : ℝ}
    (hp : Degree p m) (hq : Degree q n) (hm : m ≠ 0) (r : ℝ)
    (h : ∀ z, Mass (slice s f (p z)) (r * (slice t g (q z)).ncard)) :
    Mass s (n / m * r * t.ncard) := by
  have t' := incidence_mass ht g hq
  have e : Mass (incidence s f p) (r * (incidence t g q).ncard) := by
    refine compare t'.small Prod.snd Prod.snd r ?_
    intro z
    apply (incidence_right s f p z _).mpr
    have hq' := (incidence_right t g q z (slice t g (q z)).ncard).mpr
      ⟨ht.subset (fun _ h => h.1),rfl⟩
    rw [hq'.card]
    exact h z
  have hs := incidence_finite f hp hm e.small
  refine ⟨hs,?_⟩
  have em := (incidence_mass hs f hp).card.symm.trans e.card
  rw [t'.card] at em
  apply mul_left_cancel₀ hm
  rw [em]
  field_simp

end SatakeCount
end
end

section
noncomputable section
namespace SatakeCount
open Set
open scoped Classical
variable {G Z : Type} [Group G] {K : Subgroup G} {U N : Set G}

def cls (K : Subgroup G) (x : G) := QuotientGroup.mk (s:=K) x
def sections (K : Subgroup G) (U : Set G) (P : G → Prop) : Set (G ⧸ K) :=
  {c | ∃ u ∈ U, P u ∧ cls K u = c}

def RightInvar (K : Subgroup G) (P : G → Prop) : Prop :=
  ∀ a b : G, a⁻¹*b ∈ K → P a → P b

lemma RightInvar.shift {P : G → Prop} (h : RightInvar K P) (u : G) :
    RightInvar K (fun x => P (u*x)) := by
  intro a b he
  exact h _ _ (by simpa using he : (u * a)⁻¹ * (u * b) ∈ K)

structure Mark (K : Subgroup G) (U N : Set G) (l : G → Z) : Prop where
  respects : ∀ u ∈ U, ∀ v ∈ U, u⁻¹*v ∈ K → l u = l v
  step : ∀ u ∈ U, ∀ v ∈ N, u*v ∈ U ∧ l (u*v) = l u
  lift : ∀ u ∈ U, ∀ v ∈ U, l u = l v → ∃ w ∈ N, (u*w)⁻¹*v ∈ K

lemma Mark.descend {l : G → Z} (h : Mark K U N l) :
    ∃ L : G ⧸ K → Z, ∀ u ∈ U, L (cls K u) = l u := by
  let F (c : G ⧸ K) (u : G) := u ∈ U ∧ cls K u = c
  let L (c : G ⧸ K) := if e : ∃ u, F c u then l e.choose else l 1
  refine ⟨L,fun u hu => ?_⟩
  have ex : ∃ v, F (cls K u) v := ⟨u,hu,rfl⟩
  rw [show L (cls K u) = _ from dif_pos ex]
  exact h.respects _ ex.choose_spec.1 u hu (QuotientGroup.eq.mp ex.choose_spec.2)

lemma Mark.fiber {l : G → Z} (h : Mark K U N l) {L : G ⧸ K → Z}
    (hl : ∀ u ∈ U, L (cls K u) = l u) {P : G → Prop} (hp : RightInvar K P)
    {u : G} (hu : u ∈ U) (r : ℝ) :
    Mass (slice (sections K U P) L (l u)) r ↔
    Mass (sections K N (fun w => P (u*w))) r := by
  let f : G ⧸ K → G ⧸ K := fun c => u • c
  have fi : Function.Injective f := (MulAction.injective u)
  symm
  refine Mass.by_image f fi.injOn ?_
  ext c
  constructor
  · rintro ⟨_,⟨w,hw,he,rfl⟩,rfl⟩
    obtain ⟨huw,el⟩ := h.step u hu w hw
    exact ⟨⟨u*w,huw,he,rfl⟩,(hl _ huw).trans el⟩
  · rintro ⟨⟨v,hv,he,rfl⟩,ec⟩
    obtain ⟨w,hw,hk⟩ := h.lift u hu v hv (ec.symm.trans (hl v hv))
    have e : cls K (u*w) = cls K v := QuotientGroup.eq.mpr hk
    exact ⟨cls K w,⟨w,hw,hp _ _ (QuotientGroup.eq.mp e.symm) he,rfl⟩,e⟩

end SatakeCount
end
end

section
noncomputable section
namespace SatakeCount
open Set
variable {G Z W : Type} [Group G] {K : Subgroup G} {U N R : Set G} {ψ : G → G}

def Jacobian (K : Subgroup G) (R U : Set G) (ψ : G → G) (r : ℝ) : Prop :=
  ∀ (P : G → Prop), RightInvar K P → RightInvar K (P ∘ ψ) →
    ∀ x ∈ R, (sections K U (fun u => P (ψ x * u))).Finite →
      Mass (sections K U (fun u => P (ψ (x*u)))) (r * (sections K U (fun u => P (ψ x*u))).ncard)

lemma Jacobian.one (K : Subgroup G) (R : Set G) (ψ : G → G) :
    Jacobian K R {1} ψ 1 := by
  intro P _ _ x _ ht
  have e : sections K {1} (fun u => P (ψ (x*u))) =
      sections K {1} (fun u => P (ψ x*u)) := by
    ext c
    simp [sections]
  rw [e,one_mul]
  exact ⟨ht,rfl⟩

theorem Jacobian.step {l : G → Z} (h : Mark K U N l)
    (hru : ∀ x ∈ R, ∀ u ∈ U, x*u ∈ R)
    {p q : W → Z} {m n r : ℝ} (hp : Degree p m) (hq : Degree q n) (hm : m ≠ 0)
    (trans : ∀ x ∈ R, ∀ w : W, ∃ u ∈ U, l u = p w ∧
      (ψ x)⁻¹ * ψ (x*u) ∈ U ∧ l ((ψ x)⁻¹ * ψ (x*u)) = q w)
    (hnext : Jacobian K R N ψ r) : Jacobian K R U ψ (n / m * r) := by
  intro P hr hs x hx ht
  obtain ⟨L,hL⟩ := h.descend
  refine compare_marks ht L L hp hq hm r ?_
  intro z
  obtain ⟨u,hu,eu,hv,ev⟩ := trans x hx z
  let v := (ψ x)⁻¹ * ψ (x*u)
  let t := sections K U (fun a => P (ψ x*a))
  have sub : slice t L (q z) ⊆ t := fun _ e => e.1
  have he : Mass (slice t L (l v)) (slice t L (q z)).ncard := by
    rw [show l v = _ from ev]
    exact ⟨ht.subset sub,rfl⟩
  have hv' := (h.fiber hL (hr.shift (ψ x)) hv _).mp he
  have hfun : (fun w => P (ψ x * (v*w))) = (fun w => P (ψ (x*u) * w)) := by
    funext w
    rw [← mul_assoc,show ψ x * v = ψ (x*u) from mul_inv_cancel_left _ _]
  change Mass (sections K N (fun w => P (ψ x * (v*w)))) _ at hv'
  rw [hfun] at hv'
  have hi := hnext P hr hs (x*u) (hru x hx u hu) hv'.small
  rw [hv'.card] at hi
  rw [←eu]
  apply (h.fiber hL (hs.shift x) hu _).mpr
  simpa only [Function.comp_apply,mul_assoc] using hi

lemma Jacobian.global {r : ℝ} (h : Jacobian K R R ψ r) (ho : (1:G) ∈ R) (he : ψ 1 = 1)
    {P : G → Prop} (hr : RightInvar K P) (hs : RightInvar K (P ∘ ψ))
    (ht : (sections K R P).Finite) :
    Mass (sections K R (P ∘ ψ)) (r * (sections K R P).ncard) := by
  have h1 : (fun u => P (ψ 1 * u)) = P := by simp [he]
  have h2 : (fun u => P (ψ (1*u))) = P ∘ ψ := by simp [Function.comp_def]
  have ha := h P hr hs 1 ho
  rwa [h1,h2,imp_iff_right ht] at ha

end SatakeCount
end
end

section
noncomputable section
namespace SatakeCount
open Set
variable {G A : Type} [Group G] [AddCommGroup A]
    {K : Subgroup G} {R U N : Set G} {L : AddSubgroup A} {π : G → A} {ψ : G → G}

structure Symbol (K : Subgroup G) (U N : Set G) (π : G → A) (L : AddSubgroup A) : Prop where
  closed : ∀ u ∈ U, ∀ v ∈ U, u*v ∈ U
  add : ∀ u ∈ U, ∀ v ∈ U, π (u*v) = π u + π v
  sub : ∀ u ∈ U, ∀ v ∈ U, u⁻¹*v ∈ U ∧ π (u⁻¹*v) = π v - π u
  ker : ∀ u, u ∈ N ↔ u ∈ U ∧ π u = 0
  small : ∀ u ∈ U, u ∈ K → π u ∈ L
  onto : ∀ a : A, ∃ u ∈ U, π u = a ∧ (a ∈ L → u ∈ K)

def tag (L : AddSubgroup A) (a : A) := QuotientAddGroup.mk (s:=L) a

lemma tag_eq (L : AddSubgroup A) (u v : A) : tag L u = tag L v ↔ v-u ∈ L := by
  rw [tag,tag,QuotientAddGroup.eq,sub_eq_add_neg,add_comm]

theorem Symbol.mark (h : Symbol K U N π L) : Mark K U N (tag L ∘ π) := by
  constructor
  · intro u hu v hv e
    obtain ⟨hm,he⟩ := h.sub u hu v hv
    exact (tag_eq L _ _).mpr (he ▸ h.small _ hm e)
  · intro u hu v hv
    obtain ⟨hv',e⟩ := (h.ker v).mp hv
    exact ⟨h.closed u hu v hv',by rw [Function.comp_apply,h.add u hu v hv',e,add_zero];rfl⟩
  intro u hu v hv he
  obtain ⟨hw,ew⟩ := h.sub u hu v hv
  have hl : π (u⁻¹*v) ∈ L := by rw [ew]; exact (tag_eq L _ _).mp he
  obtain ⟨t,ht,et,kt⟩ := h.onto (π (u⁻¹*v))
  have hi : t⁻¹ ∈ U ∧ π t⁻¹ = -π t := by
    obtain ⟨h1,e1⟩ := h.sub t ht t ht
    rw [inv_mul_cancel] at h1
    rw [inv_mul_cancel,sub_self] at e1
    have h2 := h.sub t ht 1 h1
    rwa [mul_one,e1,zero_sub] at h2
  refine ⟨u⁻¹*v*t⁻¹,(h.ker _).mpr ⟨h.closed _ hw _ hi.1,?_⟩,?_⟩
  · rw [h.add _ hw _ hi.1,hi.2,et,add_neg_cancel]
  · rw [show (u*(u⁻¹*v*t⁻¹))⁻¹*v=t by group]
    exact kt hl

def Scale (L : AddSubgroup A) (f : A → A) (s : ℝ) : Prop :=
  ∃ (p q : (A ⧸ L) → (A ⧸ L)) (m n : ℝ), Degree p m ∧ Degree q n ∧ m ≠ 0 ∧
    s = n / m ∧ ∀ z, ∃ a : A, tag L a = p z ∧ tag L (f a) = q z

theorem Jacobian.symbol (h : Symbol K U N π L)
    (hru : ∀ x ∈ R, ∀ u ∈ U, x*u ∈ R)
    {f : A → A} {s r : ℝ} (hf : Scale L f s)
    (hlin : ∀ x ∈ R, ∀ u ∈ U, (ψ x)⁻¹ * ψ (x*u) ∈ U ∧
      π ((ψ x)⁻¹ * ψ (x*u)) = f (π u))
    (hnext : Jacobian K R N ψ r) : Jacobian K R U ψ (s * r) := by
  obtain ⟨p,q,m,n,hp,hq,hm,rfl,he⟩ := hf
  refine Jacobian.step h.mark hru hp hq hm ?_ hnext
  intro x hx w
  obtain ⟨a,ea,eb⟩ := he w
  obtain ⟨u,hu,eu,_⟩ := h.onto a
  obtain ⟨hv,ev⟩ := hlin x hx u hu
  exact ⟨u,hu,by rw [Function.comp_apply,eu,ea],hv,by rw [Function.comp_apply,ev,eu,eb]⟩

end SatakeCount
end
end

section
noncomputable section
namespace SatakeCount
open Set
variable {W X Y A : Type} [AddCommGroup A] {L : AddSubgroup A}
  {f : A → A} {m n : ℝ}

lemma Degree.one (X : Type) : Degree (id : X → X) 1 := by
  intro x
  rw [preimage_id]
  exact ⟨finite_singleton _,by simp⟩

lemma Degree.comp {p : W → X} {q : X → Y} (hp : Degree p m) (hq : Degree q n) :
    Degree (q ∘ p) (m*n) := by
  intro y
  let t := q ⁻¹' {y}
  have ht : Mass t n := hq y
  rw [←ht.card]
  refine compare ht.small p id m ?_
  intro x
  by_cases hx : x ∈ t
  · have e1 : slice t id x = {x} := by ext b; simp [slice]; exact fun h => h ▸ hx
    have e2 : slice ((q ∘ p) ⁻¹' {y}) p x = p ⁻¹' {x} := by
      ext b
      change (q (p b) = y ∧ p b = x) ↔ p b = x
      exact ⟨fun h => h.2,fun e => ⟨e.symm ▸ (show q x = y from hx),e⟩⟩
    rw [e1,e2,ncard_singleton,Nat.cast_one,mul_one]
    exact hp _
  · have e1 : slice t id x = ∅ := by
      ext b
      simp [slice]
      exact fun hb he => hx (he ▸ hb)
    have e2 : slice ((q ∘ p) ⁻¹' {y}) p x = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun b hb => hx (show x ∈ t from hb.2 ▸ (show p b ∈ t from hb.1)))
    rw [e1,e2,ncard_empty,Nat.cast_zero,mul_zero]
    exact ⟨finite_empty,by simp⟩

lemma tag_onto (L : AddSubgroup A) : Function.Surjective (tag L) := by
  intro c
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective c
  exact ⟨a,rfl⟩

def Contract (L : AddSubgroup A) (f : A → A) (m : ℝ) : Prop :=
  ∃ F : A ⧸ L → A ⧸ L, Degree F m ∧ ∀ a, tag L (f a) = F (tag L a)

lemma Contract.one (L : AddSubgroup A) : Contract L id 1 :=
  ⟨id,Degree.one _,fun _ => rfl⟩

lemma Contract.comp {g : A → A} (hf : Contract L f m) (hg : Contract L g n) :
    Contract L (g ∘ f) (m*n) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨G ∘ F,hF.comp hG,fun a => by rw [Function.comp_apply,eg,ef];rfl⟩

lemma Contract.iterate (hf : Contract L f m) (k : ℕ) : Contract L f^[k] (m ^ k) := by
  induction k with
  | zero => rw [pow_zero,Function.iterate_zero];exact Contract.one _
  | succ k ih =>
    rw [pow_succ,Function.iterate_succ']
    exact ih.comp hf

lemma Contract.scale (hf : Contract L f m) : Scale L f m := by
  obtain ⟨F,hF,ef⟩ := hf
  refine ⟨id,F,1,m,Degree.one _,hF,one_ne_zero,(div_one m).symm,?_⟩
  intro z
  obtain ⟨a,rfl⟩ := tag_onto L z
  exact ⟨a,rfl,ef a⟩

lemma Contract.inverse {g : A → A} (hf : Contract L f m) (hm : m ≠ 0)
    (hg : ∀ a, g (f a) = a) : Scale L g m⁻¹ := by
  obtain ⟨F,hF,ef⟩ := hf
  refine ⟨F,id,m,1,hF,Degree.one _,hm,(one_div m).symm,?_⟩
  intro z
  obtain ⟨a,rfl⟩ := tag_onto L z
  exact ⟨f a,ef a,by rw [hg];rfl⟩

lemma Contract.of_reps (f : A →+ A) (hs : Function.Surjective f)
    (hl : ∀ x ∈ L, f x ∈ L) {Z : Type} [Finite Z] (rep : Z → A)
    (hr : ∀ z, f (rep z) ∈ L) (he : ∀ x : A, f x ∈ L → ∃! z, x - rep z ∈ L) :
    Contract L f (Nat.card Z) := by
  let F := QuotientAddGroup.map L L f (show L ≤ L.comap f from fun x hx => hl x hx)
  have ef (a : A) : tag L (f a) = F (tag L a) := rfl
  refine ⟨F,?_,ef⟩
  intro c
  obtain ⟨x,rfl⟩ := tag_onto L c
  obtain ⟨a,rfl⟩ := hs x
  let b (z : Z) := tag L (a + rep z)
  have hi : Function.Injective b := by
    intro z y e
    have hy := (tag_eq L _ _).mp e
    rw [add_sub_add_left_eq_sub] at hy
    exact (he _ (hr y)).unique hy (by rw [sub_self];exact L.zero_mem)
  have hb : b '' univ = (⇑F) ⁻¹' {tag L (f a)} := by
    ext w
    constructor
    · rintro ⟨z,_,rfl⟩
      change F (tag L (a + rep z)) = tag L (f a)
      rw [←ef,map_add,tag_eq]
      simpa using L.neg_mem (hr z)
    intro hw
    obtain ⟨x,rfl⟩ := tag_onto L w
    have hz : f (x-a) ∈ L := by
      rw [map_sub]
      exact (tag_eq L _ _).mp (show tag L (f a) = tag L (f x) from Eq.symm hw)
    obtain ⟨z,hz,_⟩ := he _ hz
    exact ⟨z,mem_univ _,(tag_eq L _ _).mpr (by rw [←sub_sub];exact hz)⟩
  exact (Mass.by_image b hi.injOn hb).mp ⟨finite_univ,by rw [ncard_univ]⟩

end SatakeCount
end
end

section
noncomputable section
namespace SatakeCount
open Set
variable {D A : Type} [Field D] [AddCommGroup A] [Module D A] {L : AddSubgroup A}

lemma Contract.unit (a : D) (ha : a ≠ 0) (hl : ∀ x ∈ L, a • x ∈ L)
    (hi : ∀ x ∈ L, a⁻¹ • x ∈ L) : Contract L (fun x => a • x) 1 := by
  let f : A →+ A := ⟨⟨(a • ·),smul_zero _⟩,smul_add _⟩
  have eq : Contract L f (Nat.card Unit) := by
    apply Contract.of_reps f (fun x => ⟨a⁻¹ • x,smul_inv_smul₀ ha x⟩)
      hl (fun _ : Unit => 0) (fun _ => by rw [map_zero];exact L.zero_mem)
    intro x hx
    have e := hi _ hx
    change a⁻¹ • a • x ∈ L at e
    rw [inv_smul_smul₀ ha] at e
    exact ⟨(),by rw [sub_zero];exact e,fun _ _ => Subsingleton.elim _ _⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_unit,Nat.cast_one] at eq
  exact eq

lemma Contract.power {t : D} {m : ℝ} (ht : Contract L (fun x => t • x) m)
    (s : ℕ) : Contract L (fun x => t^s • x) (m^s) := by
  have e : (fun x : A => t^s • x) = (fun x => t • x)^[s] := by
    induction s with
    | zero => funext x;simp
    | succ s ih =>
      rw [Function.iterate_succ',← ih]
      funext x
      rw [pow_succ',mul_smul]
      rfl
  rw [e];exact ht.iterate _

lemma Contract.signed {u t : D} (ht : t ≠ 0) (hu : u ≠ 0)
    (hlu : ∀ x ∈ L, u • x ∈ L) (hli : ∀ x ∈ L, u⁻¹ • x ∈ L)
    {m : ℝ} (hm : m ≠ 0) (hshift : Contract L (fun x => t • x) m)
    (s : ℤ) : Scale L (fun x => (t ^ s * u) • x) (m ^ s) := by
  cases s with
  | ofNat n =>
    have h := ((Contract.unit u hu hlu hli).comp (hshift.power n)).scale
    rw [one_mul] at h
    simpa only [Int.ofNat_eq_natCast,zpow_natCast,mul_smul,Function.comp_def] using h
  | negSucc n =>
    have hh : ∀ x ∈ L, (u⁻¹)⁻¹ • x ∈ L := by rw [inv_inv];exact hlu
    have h := (Contract.unit u⁻¹ (inv_ne_zero hu) hli hh).comp (hshift.power (n+1))
    rw [one_mul] at h
    rw [Int.negSucc_eq,zpow_neg,zpow_neg,← Nat.cast_succ,zpow_natCast,zpow_natCast]
    apply h.inverse (pow_ne_zero _ hm)
    intro a
    rw [Function.comp_apply,←mul_smul (t^(n+1)) (u⁻¹),←mul_smul]
    have e : (t^(n+1))⁻¹ * u * (t^(n+1) * u⁻¹) = 1 := by
      rw [mul_mul_mul_comm,inv_mul_cancel₀ (pow_ne_zero _ ht),mul_inv_cancel₀ hu,mul_one]
    rw [e,one_smul]

end SatakeCount
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY
variable {n r : ℕ} {B E : Type} [Field B] [IsAlgClosed B] [Field E]
    {G : Subgroup (M B n)ˣ}

/-- A point satisfies the integral equations if all its specializations to the
base field do. We include the inverse of a putative nonzero residual. -/
lemma good_of_specializations [Algebra B E] (S : Set (MvPolynomial (Bi n) ℤ))
    (u : (M E n)ˣ) (F : Set E) (hF : F.Finite)
    (h : ∀ A : Subalgebra B E, F ⊆ A →
      ∃ a : (M A n)ˣ, ICv.mp A.val.toRingHom a = u ∧
        ∀ φ : A →+* B, ICv.good S (ICv.mp φ a)) : ICv.good S u := by
  intro f hf
  by_contra hne
  let v := ICv.ev u f
  let A := Algebra.adjoin B (insert v⁻¹ F)
  haveI : Algebra.FiniteType B A := Algebra.FiniteType.adjoin_of_finite (hF.insert _)
  obtain ⟨a,ha,hgood⟩ := h A (fun _ hx =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
  obtain ⟨φ⟩ := ICv.point B A
  have hz : φ (ICv.ev a f) = 0 := by rw [ICv.evmap]; exact hgood φ f hf
  let t : A := ⟨v⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have inj : Function.Injective A.val.toRingHom := fun _ _ he => Subtype.ext he
  have ht : ICv.ev a f * t = 1 := by
    apply inj
    rw [map_mul,ICv.evmap,ha,map_one]
    exact mul_inv_cancel₀ hne
  have eq := congrArg φ ht
  rw [map_mul,hz,zero_mul,map_one] at eq
  exact zero_ne_one eq

lemma twist_good (S : Set (MvPolynomial (Bi n) ℤ)) (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (ι : B →+* E) (σ : Equiv.Perm (Fin n))
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (g : E →+* E) (x : (M E n)ˣ) (hx : ICv.good S x) : ICv.good S (twistMap σ g x) := by
  letI := ι.toAlgebra
  let y := ICv.mp g x
  let u := twistMap σ g x
  apply good_of_specializations (B := B) S u
    (Set.range (ICv.coord y) ∪ Set.range (ICv.coord u))
    ((Set.finite_range _).union (Set.finite_range _))
  intro A hA
  obtain ⟨a,ha⟩ := ICv.lift A y (fun i => hA (Or.inl (Set.mem_range_self i)))
  obtain ⟨c,hc⟩ := ICv.lift A u (fun i => hA (Or.inr (Set.mem_range_self i)))
  let η := A.val.toRingHom
  have inj : Function.Injective η := fun _ _ he => Subtype.ext he
  have hg : ICv.good S a := (reflect_good η inj a).mp (ha.symm ▸ ICv.go g hx)
  have eq (i j : Fin n) : c.val (σ i) (σ j) = a.val i j := by
    apply inj
    have h1 : η (c.val (σ i) (σ j)) = u.val (σ i) (σ j) :=
      congrArg (fun v : (M E n)ˣ => v.val (σ i) (σ j)) hc
    have h2 : η (a.val i j) = y.val i j := congrArg (fun v : (M E n)ˣ => v.val i j) ha
    rw [h1,h2]
    unfold u
    rw [twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rfl
  refine ⟨c,hc,?_⟩
  intro φ
  obtain ⟨z,hz,he⟩ := hs (ICv.mp φ a) ((hS _).mpr (ICv.go φ hg))
  have ez : ICv.mp φ c = z := by
    apply Units.ext
    ext i j
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [he]
    exact congrArg φ (eq i j)
  rw [ez]
  exact (hS z).mp hz

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY
variable {n r : ℕ} {R T : Type} [CommRing R] [CommRing T]
    {B E : Type} [Field B] [IsAlgClosed B] [Field E]
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)}

lemma diagUnit_cancel (v : Fin n → ℤ) (z : Rˣ) :
    Matrix.diagonal (fun i => (z ^ v i).val) *
      Matrix.diagonal (fun i => (z⁻¹ ^ v i).val) = (1 : M R n) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, inv_zpow, ←Units.val_mul,
      mul_inv_cancel, Units.val_one]
  · rw [Matrix.diagonal_apply_ne _ he,Matrix.one_apply_ne he]

def diagUnit (w : Fin n → Lattice r) (e : Lattice r) (z : Rˣ) : (M R n)ˣ where
  val := Matrix.diagonal (fun i => (z ^ grade w e i).val)
  inv := Matrix.diagonal (fun i => (z⁻¹ ^ grade w e i).val)
  val_inv := diagUnit_cancel (grade w e) z
  inv_val := by simpa only [inv_inv] using diagUnit_cancel (grade w e) z⁻¹

lemma diagUnit_val (w : Fin n → Lattice r) (e : Lattice r) (z : Eˣ) :
    (diagUnit w e z).val = pt (grade w e) z := rfl

lemma diagUnit_inv (w : Fin n → Lattice r) (e : Lattice r) (z : Eˣ) :
    (diagUnit w e z).inv = pt (grade w e) z⁻¹ := rfl

lemma diagUnit_map (w : Fin n → Lattice r) (e : Lattice r) (φ : R →+* T) (z : Rˣ) :
    ICv.mp φ (diagUnit w e z) = diagUnit w e (Units.map φ.toMonoidHom z) := by
  apply Units.ext
  ext i j
  change φ (Matrix.diagonal (fun a => (z ^ grade w e a).val) i j) =
    Matrix.diagonal (fun a => ((Units.map φ.toMonoidHom z) ^ grade w e a).val) i j
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ←map_zpow]
    rfl
  · rw [Matrix.diagonal_apply_ne _ he,Matrix.diagonal_apply_ne _ he,map_zero]

theorem model.diagUnit_good (hG : model G w D)
    (S : Set (MvPolynomial (Bi n) ℤ)) (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (ι : B →+* E) (e : Lattice r) (z : Eˣ) : ICv.good S (diagUnit w e z) := by
  letI := ι.toAlgebra
  apply good_of_specializations (B := B) S _ {z.val,z.inv}
    ((Set.finite_singleton _).insert _)
  intro A hA
  let a : Aˣ :=
    { val := ⟨z.val,hA (Set.mem_insert _ _)⟩
      inv := ⟨z.inv,hA (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
      val_inv := Subtype.ext z.val_inv
      inv_val := Subtype.ext z.inv_val }
  refine ⟨diagUnit w e a,?_,?_⟩
  · rw [diagUnit_map,show Units.map A.val.toRingHom.toMonoidHom a = z from Units.ext rfl]
  · intro φ
    rw [diagUnit_map]
    apply (hS _).mp
    apply of_mem_mats
    exact hG.grade_co e _

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN Descent SatakeCount

structure PlaceData (K E : Type) [Field K] [Field E] (n : ℕ) where
  ρ : K →+* E
  f : K →+* K
  g : E →+* E
  σ : Equiv.Perm (Fin n)
  const : ∀ c, g (ρ c) = ρ (f c)
  A : Subring E
  O : Subring E
  F : Subfield E
  fixed : ∀ x : E, x ∈ F ↔ x ∈ A ∧ g x = x
  fieldLang : RingData ρ g A
  ringLang : RingData ρ g (A ⊓ O)
  S : Set (MvPolynomial (Bi n) ℤ)
  Q : Subgroup (M E n)ˣ
  good : ∀ x, x ∈ Q ↔ ICv.good S x
  stable : ∀ x ∈ Q, twistMap σ g x ∈ Q
  H : Subgroup (M E n)ˣ
  C : Subgroup H
  local_mem : ∀ x, x ∈ H ↔ ICv.good S x ∧ (∀ i j, x.val i j ∈ A) ∧ twistMap σ g x = x
  compact_mem : ∀ x : H, x ∈ C ↔ ∀ i j, x.val.val i j ∈ O ∧ x.val.inv i j ∈ O

variable {K E : Type} [Field K] [Field E] {n r : ℕ}
    {J : Type} [Fintype J] [DecidableEq J]
    {v : Fin n → ℤ} {m : ℤ}

def stages (H : Subgroup (M E n)ˣ) (v : Fin n → ℤ) (m : ℤ) : Set H :=
  {x | High v m (x.val.val-1)}

def integralVec (F : Subfield E) (O : Subring E) (J : Type) : AddSubgroup (J → F) :=
  ⟨⟨⟨{t | ∀ i, (t i).val ∈ O},fun {x y} hx hy i => O.add_mem (hx i) (hy i)⟩,
    fun _ => O.zero_mem⟩,fun {x} hx i => O.neg_mem (hx i)⟩

def pull (F : Subfield E) (x : E) : F := by
  classical
  exact if h : x ∈ F then ⟨x,h⟩ else 0

lemma pull_val (F : Subfield E) {x : E} (hx : x ∈ F) : (pull F x).val = x := by
  simp [pull,hx]

namespace PlaceData
variable (L : PlaceData K E n)

def lin (P : Frame K J n) (t : J → L.F) : M E n := P.encode L.ρ (L.F.subtype ∘ t)
def read (P : Frame K J n) (v : Fin n → ℤ) (m : ℤ) (x : L.H) : J → L.F :=
  fun i => pull L.F (P.decode L.ρ (piece v m x.val.val) i)

lemma lin_inj (P : Frame K J n) : Function.Injective (L.lin P) := by
  intro a b e
  exact funext fun i => Subtype.ext (congrFun (P.inj L.ρ e) i)
lemma lin_zero (P : Frame K J n) : L.lin P 0 = 0 := P.enc_zero L.ρ
lemma lin_add (P : Frame K J n) (x y : J → L.F) :
    L.lin P (x+y) = L.lin P x + L.lin P y := P.enc_add L.ρ _ _
lemma lin_sub (P : Frame K J n) (x y : J → L.F) :
    L.lin P (x-y) = L.lin P x - L.lin P y := P.enc_sub L.ρ _ _
lemma lin_smul (P : Frame K J n) (a : L.F) (x : J → L.F) :
    L.lin P (a • x) = a.val • L.lin P x := P.enc_smul L.ρ _ _

lemma to_layer {x : L.H} (hx : x ∈ stages L.H v m) :
    Layer L.Q L.A v m x.val := by
  obtain ⟨hg,ha,_⟩ := (L.local_mem _).mp x.property
  exact ⟨(L.good _).mpr hg,hx,ha⟩

lemma fixed_read {P : Frame K J n} (hp : P.Fixed L.σ L.f)
    (hP : Realizes P L.ρ L.S v m) (hv : ∀ i, v (L.σ i) = v i)
    {x : L.H} (hx : x ∈ stages L.H v m) :
    L.F.subtype ∘ L.read P v m x = P.decode L.ρ (piece v m x.val.val) := by
  obtain ⟨hg,ha,he⟩ := (L.local_mem _).mp x.property
  have hfit := hP.1 _ hg hx
  let t := P.decode L.ρ (piece v m x.val.val)
  have ht : P.encode L.ρ t = piece v m x.val.val := hfit
  have hf : L.g ∘ t = t := by
    apply P.inj L.ρ
    rw [←P.equivariant L.ρ hp L.g L.const,ht,←sem_piece hv,he]
  have hm : ∀ i, t i ∈ L.A := P.dec_mem L.ρ L.A L.fieldLang.const (by
    intro i j
    rw [piece,Matrix.of_apply]
    split
    · exact ha _ _
    · exact L.A.zero_mem)
  funext i
  exact pull_val _ ((L.fixed (t i)).mpr ⟨hm i,congrFun hf i⟩)

lemma lin_read {P : Frame K J n} (hp : P.Fixed L.σ L.f)
    (hP : Realizes P L.ρ L.S v m) (hv : ∀ i, v (L.σ i) = v i)
    {x : L.H} (hx : x ∈ stages L.H v m) :
    L.lin P (L.read P v m x) = piece v m x.val.val := by
  rw [lin,L.fixed_read hp hP hv hx]
  exact hP.1 x.val ((L.local_mem _).mp x.property).1 hx

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open SatakeCount

variable {E : Type} [Field E] {F : Subfield E} {O : Subring E} {t : Fˣ} {q : ℕ}

structure Digits (F : Subfield E) (O : Subring E) (t : Fˣ) (q : ℕ) : Prop where
  ht : t.val.val ∈ O
  reps : ∃ rep : Fin q → F, (∀ z, (t.val * rep z).val ∈ O) ∧
    ∀ x : F, (t.val*x).val ∈ O → ∃! z, (x-rep z).val ∈ O

lemma integralVec_smul (J : Type) {c : F} (hc : c.val ∈ O) :
    ∀ v ∈ integralVec F O J, c • v ∈ integralVec F O J := by
  intro v hv i
  exact O.mul_mem hc (hv i)

lemma Digits.contract (hd : Digits F O t q) (J : Type) [Fintype J] :
    Contract (integralVec F O J) (fun v => t.val • v) ((q : ℝ) ^ Fintype.card J) := by
  classical
  obtain ⟨rep,hrep,huniq⟩ := hd.reps
  let f : (J → F) →+ (J → F) := ⟨⟨(t.val • ·),smul_zero _⟩,smul_add _⟩
  let repJ : (J → Fin q) → (J → F) := fun z i => rep (z i)
  have hc : Contract (integralVec F O J) f (Nat.card (J → Fin q)) := by
    apply Contract.of_reps f (fun v => ⟨t.val⁻¹ • v,smul_inv_smul₀ t.ne_zero v⟩)
      (integralVec_smul J hd.ht) repJ (fun z i => hrep (z i))
    intro v hv
    have h (i : J) : ∃! z, (v i - rep z).val ∈ O := huniq (v i) (hv i)
    choose z hz using fun i => (h i).exists
    refine ⟨z,hz,?_⟩
    intro z' hz'
    exact funext fun i => (h i).unique (hz' i) (hz i)
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hc
  exact hc

theorem Digits.scale (hd : Digits F O t q) (hq : 0 < q) (J : Type) [Fintype J]
    (x : F) (s : ℤ) (hu : ∃ u : Fˣ, u.val.val ∈ O ∧ u.inv.val ∈ O ∧ x = t.val^s*u.val) :
    Scale (integralVec F O J) (fun v => x • v) ((q : ℝ)^((Fintype.card J : ℤ) * s)) := by
  obtain ⟨u,hu,hi,rfl⟩ := hu
  have hi' : (u.val⁻¹).val ∈ O := by
    rw [←Units.val_inv_eq_inv_val]
    exact hi
  have hne : (q : ℝ) ^ Fintype.card J ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  rw [zpow_mul,zpow_natCast]
  exact Contract.signed t.ne_zero u.ne_zero (integralVec_smul J hu) (integralVec_smul J hi')
    hne (hd.contract J) s

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN Descent SatakeCount
variable {K E : Type} [Field K] [Field E] {n r : ℕ}
    {J : Type} [Fintype J] [DecidableEq J] {v : Fin n → ℤ} {m : ℤ}
    {D : Finset (Lattice r × Lattice r)} {b : Lattice r}

namespace PlaceData
variable (L : PlaceData K E n) {P : Frame K J n}

lemma vec_lift (frame : Frames D b v L.S L.σ L.f L.ρ)
    (hv : ∀ i, v (L.σ i) = v i) (hm : 0 < m)
    (hp : P.Fixed L.σ L.f) (hP : Realizes P L.ρ L.S v m)
    (R : Subring E) (hr : RingData L.ρ L.g R) (le : R ≤ L.A)
    (t : J → L.F) (ht : ∀ i, (t i).val ∈ R) :
    ∃ x ∈ stages L.H v m, L.read P v m x = t ∧ ∀ i j, x.val.val i j ∈ R := by
  obtain ⟨a,ha,hh,he,haR,_⟩ := hP.2 R R hr.const hr.const (L.F.subtype ∘ t) ht
  have hc : sem L.σ L.g (piece v m a.val) = piece v m a.val := by
    rw [he,P.equivariant L.ρ hp L.g L.const]
    exact congrArg (P.encode L.ρ) (funext fun i => ((L.fixed _).mp (t i).property).2)
  have hrep := frame.repair hr L.good hv L.stable L.const
  obtain ⟨y,hy,hyf,hye⟩ := hrep.fixed_lift hm
    (show Layer L.Q R v m a from ⟨(L.good _).mpr ha,hh,haR⟩) hc
  have ym := (L.local_mem y).mpr ⟨(L.good _).mp hy.mem,fun i j => le (hy.entry i j),hyf⟩
  let x : L.H := ⟨y,ym⟩
  have hx : x ∈ stages L.H v m := hy.high
  refine ⟨x,hx,L.lin_inj P ?_,hy.entry⟩
  rw [L.lin_read hp hP hv hx]
  exact hye.trans he

theorem symbol (frame : Frames D b v L.S L.σ L.f L.ρ) (hv : ∀ i, v (L.σ i) = v i)
    (hm : 0 < m) (hp : P.Fixed L.σ L.f) (hP : Realizes P L.ρ L.S v m) :
    Symbol L.C (stages L.H v m) (stages L.H v (m+1)) (L.read P v m)
      (integralVec L.F L.O J) := by
  constructor
  · intro x hx y hy
    exact (level_mul hm (show High v m (x.val.val-1) from hx)
      (show High v m (y.val.val-1) from hy)).1
  · intro x hx y hy
    have hxy := (L.to_layer hx).mul (L.to_layer hy) hm
    have hu : x*y ∈ stages L.H v m := hxy.high
    apply L.lin_inj P
    rw [L.lin_add,L.lin_read hp hP hv hu,L.lin_read hp hP hv hx,L.lin_read hp hP hv hy]
    exact (L.to_layer hx).part_mul (L.to_layer hy) hm
  · intro x hx y hy
    have hi := (L.to_layer hx).inv hm
    have hu : x⁻¹*y ∈ stages L.H v m := (hi.mul (L.to_layer hy) hm).high
    refine ⟨hu,L.lin_inj P ?_⟩
    rw [L.lin_sub,L.lin_read hp hP hv hu,L.lin_read hp hP hv hx,L.lin_read hp hP hv hy]
    exact (hi.part_mul (L.to_layer hy) hm).trans (by
      rw [(L.to_layer hx).part_inv hm,sub_eq_add_neg,add_comm])
  · intro x
    change High v (m+1) (x.val.val-1) ↔ High v m (x.val.val-1) ∧ _
    rw [next_iff hm]
    apply and_congr_right
    intro hx
    rw [← L.lin_read hp hP hv (show x ∈ stages L.H v m from hx),
      ←L.lin_zero P,(L.lin_inj P).eq_iff]
  · intro x hx hC
    have hconst (a : K) := (L.ringLang.const a).2
    have h := P.dec_mem L.ρ L.O hconst (x:=piece v m x.val.val) (by
      intro i j
      rw [piece,Matrix.of_apply]
      split
      · exact ((L.compact_mem _).mp hC i j).1
      · exact L.O.zero_mem)
    intro i
    change (L.F.subtype ∘ L.read P v m x) i ∈ L.O
    rw [L.fixed_read hp hP hv hx]
    exact h i
  · intro t
    have ht (i : J) := ((L.fixed _).mp (t i).property).1
    by_cases htO : t ∈ integralVec L.F L.O J
    · obtain ⟨x,hx,e,hi⟩ := L.vec_lift frame hv hm hp hP _ L.ringLang inf_le_left t
        (fun i => ⟨ht i,htO i⟩)
      have hu (i j) : x.val.val i j ∈ L.O := (hi i j).2
      have hz := mat_inv_mem L.O (x:=x.val) hm hx hu
      exact ⟨x,hx,e,fun _ => (L.compact_mem x).mpr fun i j => ⟨hu i j,hz i j⟩⟩
    obtain ⟨x,hx,e,_⟩ := L.vec_lift frame hv hm hp hP _ L.fieldLang le_rfl t ht
    exact ⟨x,hx,e,fun h => (htO h).elim⟩

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading
variable {B k : Type} [Field B] [Field k] {n r : ℕ} {G : Subgroup (M B n)ˣ}
    {L : Subgroup (M k n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

theorem dual_normalizer [IsAlgClosed B] [IsAlgClosed k]
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (h : Lattice r) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    (hf : ∀ i, grade w h (σ i) = grade w h i)
    {z z' : Fin r → kˣ} (he : ∃ b : L, tor u z' = b.val.val * tor u z * rot τ b.val.inv) :
    ∃ x ∈ L, x ∈ Subgroup.normalizer (torGroup L) ∧
      tor u z' = x.val * tor u z * rot τ x.inv :=
  hL.twisted_normalizer (dualHeight w h) (hG.gram_regular_swap h hr) τ
    (grade_dualHeight w u h σ τ hp hf) he
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading
open scoped Classical

variable {k : Type} [Field k] {n r : ℕ} {L : Subgroup (M k n)ˣ}
    {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {τ : Equiv.Perm (Fin n)} {x c y : (M k n)ˣ} {z : Fin r → kˣ}

/-- Every admissible matrix moves the given degree vector by a permutation.
Only finitely many distinct scores need to be compared. -/
lemma maximal_score (P : (M k n)ˣ → Prop) (v : Fin n → ℤ)
    (hex : ∃ b v', P b ∧ WN.Rel v' v b.val) :
    ∃ c a, P c ∧ WN.Rel a v c.val ∧
      ∀ b v', P b → WN.Rel v' v b.val → score v v' ≤ score v a := by
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter
    (fun π => ∃ b, P b ∧ WN.Rel (v ∘ π) v b.val)
  have pick (b : (M k n)ˣ) (a : Fin n → ℤ) (hb : P b) (ha : WN.Rel a v b.val) :
      ∃ π ∈ S, a = v ∘ π := by
    obtain ⟨π,hπ⟩ := WY.nz_perm b.val ((Matrix.isUnit_iff_isUnit_det _).mp b.isUnit)
    have he : a = v ∘ π := funext fun i => ha i _ (hπ i)
    exact ⟨π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hb,he ▸ ha⟩,he⟩
  obtain ⟨b,a,hb,ha⟩ := hex
  obtain ⟨π,hπ,_⟩ := pick b a hb ha
  obtain ⟨ρ,hρ,hmax⟩ := Finset.exists_max_image S (fun π => score v (v ∘ π)) ⟨π,hπ⟩
  obtain ⟨c,hc,he⟩ := (Finset.mem_filter.mp hρ).2
  refine ⟨c,v ∘ ρ,hc,he,?_⟩
  intro d a' hd ha'
  obtain ⟨δ,hδ,rfl⟩ := pick d a' hd ha'
  exact hmax δ hδ

def TwistOrbit (L : Subgroup (M k n)ˣ) (u : Fin n → Lattice r) (τ : Equiv.Perm (Fin n))
    (x : (M k n)ˣ) (z : Fin r → kˣ) (c : (M k n)ˣ) : Prop :=
  c ∈ L ∧ c ∈ Subgroup.normalizer (torGroup L) ∧
    rot τ (x * c⁻¹).val = (x * c⁻¹).val ∧
    ∃ z' : Fin r → kˣ, tor u z' = c.val * tor u z * rot τ c.inv

lemma TwistOrbit.self (hx : x ∈ L) (hn : x ∈ Subgroup.normalizer (torGroup L))
    {z' : Fin r → kˣ} (he : tor u z' = x.val * tor u z * rot τ x.inv) :
    TwistOrbit L u τ x z x := by
  refine ⟨hx,hn,?_,z',he⟩
  rw [mul_inv_cancel]
  exact rot_one τ

lemma fixed_inverse_matrix (hr : rot τ y.val = y.val) : rot τ y.inv = y.inv := by
  have h : rot τ y.inv * y.val = 1 := by
    rw [← hr,← rot_mul,y.inv_val,rot_one]
  calc
    _ = rot τ y.inv * (y.val * y.inv) := by rw [y.val_inv,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,h,one_mul]

lemma TwistOrbit.step (hL : model L u D) (hc : TwistOrbit L u τ x z c)
    (hy : y ∈ L) (hn : y ∈ Subgroup.normalizer (torGroup L))
    (hr : rot τ y.val = y.val) : TwistOrbit L u τ x z (y*c) := by
  obtain ⟨hm,hnc,hfix,z',he⟩ := hc
  have hi := fixed_inverse_matrix hr
  refine ⟨L.mul_mem hy hm,
    (Subgroup.normalizer (↑(torGroup L) : Set (M k n)ˣ)).mul_mem hn hnc,?_,?_⟩
  · rw [show x * (y*c)⁻¹ = (x*c⁻¹)*y⁻¹ by group]
    change rot τ ((x*c⁻¹).val * y.inv) = (x*c⁻¹).val * y.inv
    rw [rot_mul,hfix,hi]
  · have ht : T (mats L) (y.val * tor u z' * y.val⁻¹) :=
      (torGroup_normal hy hn).2.1 _ ⟨hL.2.2.2.2.1 z',tor_diag u z'⟩
    obtain ⟨s,hs⟩ := hL.diag_of_comm ht.1 (fun t => comm_diag ht.2 (tor_diag u t))
    refine ⟨s,?_⟩
    change tor u s = y.val * c.val * tor u z * rot τ (c.inv*y.inv)
    rw [← hs,he,Matrix.inv_eq_right_inv y.val_inv,rot_mul,hi]
    simp only [Matrix.mul_assoc]

lemma TwistOrbit.finish (hx : x ∈ L) (hn : x ∈ Subgroup.normalizer (torGroup L))
    (hc : TwistOrbit L u τ x z c) (ht : c ∈ torGroup L) :
    ∃ x₀ ∈ L, rot τ x₀.val = x₀.val ∧ x*x₀⁻¹ ∈ torGroup L := by
  refine ⟨x*c⁻¹,L.mul_mem hx (L.inv_mem hc.1),hc.2.2.1,?_⟩
  rw [show x * (x*c⁻¹)⁻¹ = x*c*x⁻¹ by group]
  exact (Subgroup.mem_normalizer_iff.mp hn c).mp ht

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeLeading
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

lemma pt_block [Infinite k] (a : Fin n → ℤ) (x : M k n) :
    block a x ↔ ∀ c : kˣ, pt a c * x = x * pt a c := by
  constructor
  · intro hx c
    ext i j
    rw [pt,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h : a i = a j
    · rw [h,mul_comm]
    · rw [hx _ _ h,mul_zero,zero_mul]
  intro he i j hij
  by_contra hn
  apply hij
  apply zpow_eq_ext (k:=k)
  intro c
  have e := congrArg (fun y : M k n => y i j) (he c)
  rw [pt,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (x i j)] at e
  exact mul_right_cancel₀ hn e

lemma model.middle [IsAlgClosed k] (h : model G w D)
    (a : Lattice r) (hr : ∀ d ∈ D, pairing d.1 a ≠ 0)
    {b : (M k n)ˣ} (hb : b ∈ G) :
    ∃ y ∈ G, y ∈ Subgroup.normalizer (torGroup G) ∧
      (y ∈ torGroup G → SatakeLeading.upper (grade w a) b.val) ∧
      ∀ (s : Equiv.Perm (Fin n)) (d : M k n), (∀ i, grade w a (s i) = grade w a i) →
        lead d = d → (∀ i, d i i ≠ 0) →
        d * rot s b.val = b.val * d → d * rot s y.val = y.val * d := by
  obtain ⟨v,hv,href⟩ := refine_order (group G) (h.grade_co a)
  obtain ⟨p,q,y,hp,hq,hp₀,hq₀,hy,e⟩ := bruhat (group G) h.irreducible h.isClosed
    h.param h.maximal h.rank _ hv.1 _ (mats_mem hb)
  obtain ⟨P,hP,rfl⟩ := hp
  obtain ⟨Q,hQ,rfl⟩ := hq
  obtain ⟨Y,hY,ey⟩ := hy.1
  have hy' : normal (mats G) Y.val := ey.symm ▸ hy
  have eb : b = P * Y * Q := by
    apply Units.ext
    change b.val = P.val * Y.val * Q.val
    rw [ey,e]
  have upper_inv (x : (M k n)ˣ) (hx : x ∈ G) (hu : WN.High v 0 x.val) :
      SatakeLeading.upper (grade w a) x.inv := by
    change SatakeLeading.upper _ (x⁻¹).val
    apply (h.borel hr hv href (mats_mem (G.inv_mem hx)) ?_).1
    rw [Matrix.coe_units_inv]
    exact hu.inv x.isUnit
  obtain ⟨hp,hp'⟩ := h.borel hr hv href (mats_mem hP) hp₀
  obtain ⟨hq,hq'⟩ := h.borel hr hv href (mats_mem hQ) hq₀
  let R := leadUnit P hp (upper_inv P hP hp₀)
  let S := leadUnit Q hq (upper_inv Q hQ hq₀)
  have hR : R ∈ torGroup G := hp'
  have hS : S ∈ torGroup G := hq'
  have yn := normal_torGroup hy'
  let U := Subgroup.normalizer ((torGroup G) : Set (M k n)ˣ)
  have nr : R ∈ U := (Subgroup.le_normalizer (H := torGroup G)) hR
  have ns : S ∈ U := (Subgroup.le_normalizer (H := torGroup G)) hS
  have de (x : (M k n)ˣ) (hx : x ∈ torGroup G) : lead x.val = x.val :=
    (diag_eq (show T (mats G) x.val from hx).2).symm
  have ad := adapted_of_normalizer (torGroup G) de (same_grade (h.grade_co a)) yn
  refine ⟨R*Y*S, G.mul_mem (G.mul_mem (torGroup_le _ hR) hY) (torGroup_le _ hS),
    U.mul_mem (U.mul_mem nr yn) ns,?_,?_⟩
  · intro hh
    have hyt : Y ∈ torGroup G := by
      have e := (torGroup G).mul_mem ((torGroup G).mul_mem
        ((torGroup G).inv_mem hR) hh) ((torGroup G).inv_mem hS)
      simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using e
    rw [eb,Units.val_mul,Units.val_mul]
    exact multiply_upper (multiply_upper hp (diag_upper _ (de _ hyt))) hq
  intro s d hs hd hn he
  rw [eb] at he
  exact (twist_iff _ s).mp (SatakeLeading.normalizer P Y Q hs ad hp (upper_inv P hP hp₀)
    hq (upper_inv Q hQ hq₀) hd hd hn ((twist_iff _ s).mpr he))

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading
variable {k : Type} [Field k] {n r : ℕ} {L : Subgroup (M k n)ˣ}
    {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

theorem middle_fixed [IsAlgClosed k] (hL : model L u D) (a : Lattice r)
    (hreg : ∀ d ∈ D, pairing d.1 a ≠ 0) (τ : Equiv.Perm (Fin n))
    (hvτ : ∀ i, grade u a (τ i) = grade u a i)
    (v' : Fin n → ℤ) (p q : ℤ) {z : (M k n)ˣ} (hz : z ∈ L)
    (hrot : rot τ z.val = z.val) (hup : SatakeLeading.upper (grade u a) z.val)
    (hne : z.val ≠ 1) (hb : block (fun i => q * grade u a i + p * v' i) z.val)
    (hd : ∀ i, z.val i i = 1) :
    ∃ y ∈ L, y ∈ Subgroup.normalizer (torGroup L) ∧ rot τ y.val = y.val ∧
      y ∉ torGroup L ∧ block (fun i => q * grade u a i + p * v' i) y.val := by
  have hn (x : Lattice r) : pairing x (-a) = -pairing x a := by
    simp [pairing, Finset.sum_neg_distrib]
  have hg (i : Fin n) : grade u (-a) i = -grade u a i := hn _
  obtain ⟨y,hy,hyn,hyu,htt⟩ := hL.middle (-a)
    (fun d h => (hn _).trans_ne (neg_ne_zero.mpr (hreg d h))) hz
  refine ⟨y,hy,hyn,?_,?_,?_⟩
  · have he := htt τ 1 (fun i => by rw [hg,hg,hvτ]) lead_one
      (fun i => by rw [Matrix.one_apply_eq];exact one_ne_zero) (by rw [hrot,one_mul,mul_one])
    rwa [one_mul,mul_one] at he
  · intro h
    apply hne
    ext i j
    by_cases e : i = j
    · subst j
      rw [hd,Matrix.one_apply_eq]
    rw [Matrix.one_apply_ne e]
    rcases le_total (grade u a i) (grade u a j) with hle | hge
    · exact hup i j e hle
    · exact hyu h i j e (by rw [hg,hg];exact neg_le_neg hge)
  · let b := fun i => q * grade u a i + p * v' i
    apply (pt_block b _).mpr
    intro c
    have nz (i : Fin n) : pt b c i i ≠ 0 := by
      rw [pt,Matrix.diagonal_apply_eq]
      exact Units.ne_zero _
    exact htt 1 (pt b c) (fun _ => rfl) (diag_eq (pt_diag _ _)).symm nz
      ((pt_block b _).mp hb c)

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading

variable {k l Γ : Type} [Field k] [Field l] [Group Γ]
    {n r : ℕ} {G : Subgroup (M k n)ˣ} {L : Subgroup (M l n)ˣ}
    {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    [IsAlgClosed k] [IsAlgClosed l] [CharZero l]

/-- The dual normalizer has a fixed representative in its torus coset.
A maximal score can only occur in the torus, since in every other case
a nonzero pinned orbit sum provides a fixed normalizer improving it. -/
theorem pinned_representative
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (h : Lattice r) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Γ →* Equiv.Perm (Fin n)) (g : Γ)
    (hp : ∀ γ i j, pairing (w (σ γ i)) (u (τ γ j)) = pairing (w i) (u j))
    (hf : ∀ i, grade w h (σ g i) = grade w h i)
    (hs : ∀ γ : Γ, ∀ b ∈ L, ∃ c ∈ L, c.val = rot (τ γ⁻¹) b.val)
    (hpin : Pinned L w u D h σ τ)
    {x : (M l n)ˣ} (hx : x ∈ L) (hn : x ∈ Subgroup.normalizer (torGroup L))
    {z z' : Fin r → lˣ} (he : tor u z' = x.val * tor u z * rot (τ g) x.inv) :
    ∃ x₀ ∈ L, rot (τ g) x₀.val = x₀.val ∧ x*x₀⁻¹ ∈ torGroup L := by
  let a := dualHeight w h
  let v := grade u a
  have hreg := hG.gram_regular_swap h hr
  have hτ := grade_dualHeight w u h (σ g) (τ g) (hp g) hf
  obtain ⟨π,_,hπ⟩ := hL.normal_grade_perm hx hn
  have hself := TwistOrbit.self hx hn he
  obtain ⟨c,b,hc,hb,hmax⟩ := maximal_score (TwistOrbit L u (τ g) x z) v
    ⟨x,v ∘ π,hself,hπ a⟩
  apply TwistOrbit.finish hx hn hc
  by_contra hnt
  obtain ⟨z'',he'⟩ := hc.2.2.2
  obtain ⟨a',X,p,q,hrel,hX,hX0,hp',hq,hrot,hdir⟩ :=
    pinned_direction hG hL h hr σ τ g hp hf hs hpin hc.1 hc.2.1 hnt he'
  have eb : b = grade u a' := rel_unique hc.1 hb hrel
  obtain ⟨s,hsm,hsr,hsu,hsne,hsb,hsd⟩ :=
    exp_element hL v (grade u a') (τ g) hX hX0 hp' hq hrot hdir
  obtain ⟨y,hy,hyn,hyr,hyt,hyb⟩ :=
    middle_fixed hL a hreg (τ g) hτ (grade u a') p q hsm hsr hsu hsne hsb hsd
  obtain ⟨ρ,hρ,hgain⟩ := hL.score_move a a' hreg hp' hq hy hyn hyt hyb
  have hm := hmax (y*c) (grade u a' ∘ ρ) (TwistOrbit.step hL hc hy hyn hyr)
    (rel_product hρ hrel)
  rw [eb] at hm
  exact hgain.not_ge hm

/-- Equality of the twisted parameters on the transported fixed lattice. -/
theorem pinned_character
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (h : Lattice r) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Γ →* Equiv.Perm (Fin n)) (g : Γ)
    (hp : ∀ γ i j, pairing (w (σ γ i)) (u (τ γ j)) = pairing (w i) (u j))
    (hf : ∀ i, grade w h (σ g i) = grade w h i)
    (hs : ∀ γ : Γ, ∀ b ∈ L, ∃ c ∈ L, c.val = rot (τ γ⁻¹) b.val)
    (hpin : Pinned L w u D h σ τ)
    {x : (M l n)ˣ} (hx : x ∈ L) (hn : x ∈ Subgroup.normalizer (torGroup L))
    {z z' : Fin r → lˣ} (he : tor u z' = x.val * tor u z * rot (τ g) x.inv)
    {A : Lattice r ≃ₗ[ℤ] Lattice r}
    (hA : ∀ j b, x.val j b ≠ 0 → A (u b) = u j)
    {e : Lattice r} (hfix : ∀ i, grade w (A e) (σ g i) = grade w (A e) i) :
    chi z' (A e) = chi z e := by
  obtain ⟨x₀,hx₀,hrot,ht⟩ :=
    pinned_representative hG hL h hr σ τ g hp hf hs hpin hx hn he
  exact match_character hG hL (σ g) (τ g) (hp g) he hA hfix hx₀ hrot ht

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading
variable {B k Γ : Type} [Field B] [Field k] [Group Γ] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}
    {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {S : Set (MvPolynomial (Bi n) ℤ)}

def StableDegree (w : Fin n → Lattice r) (σ : Equiv.Perm (Fin n)) (e : Lattice r) : Prop :=
  ∀ i, grade w e (σ i) = grade w e i

lemma degree_iff (σ : Equiv.Perm (Fin n)) (f : B →+* B)
    {y : (M B n)ˣ} (ht : twistMap σ f y = y) {A : Lattice r ≃ₗ[ℤ] Lattice r}
    (ha : ∀ e i a, y.val i a ≠ 0 → pairing (w i) (A e) = pairing (w a) e)
    (e : Lattice r) : StableDegree w σ (A e) ↔ StableDegree w σ e := by
  obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((Matrix.isUnit_iff_isUnit_det _).mp y.isUnit)
  have hσ (i : Fin n) : y.val (σ i) (σ (π i)) ≠ 0 := by
    conv_lhs => rw [←ht,twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (map_ne_zero _).mpr (hπ i)
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := π.surjective j
    exact (ha e _ _ (hσ i)).symm.trans ((h i).trans (ha e _ _ (hπ i)))
  · intro h i
    exact (ha e _ _ (hσ i)).trans ((h _).trans (ha e _ _ (hπ i)).symm)

theorem weyl_bridge [IsAlgClosed B] [IsAlgClosed k] [CharZero k]
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (hg : ∀ x, x ∈ G ↔ ICv.good S x)
    (h : Lattice r) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Γ →* Equiv.Perm (Fin n)) (g : Γ)
    (hp : ∀ γ i j, pairing (w (σ γ i)) (u (τ γ j)) = pairing (w i) (u j))
    (hf : ∀ i, grade w h (σ g i) = grade w h i)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hsL : ∀ γ : Γ, ∀ b ∈ L, ∃ c ∈ L, c.val = rot (τ γ⁻¹) b.val)
    (hpin : Pinned L w u D h σ τ)
    {z z' : Fin r → kˣ} (he : ∃ b : L, tor u z' = b.val.val * tor u z * rot (τ g) b.val.inv)
    (f : B →+* B) {q : ℕ} (hq : 1 < q) (hpow : ∀ z, f z = z ^ q) :
    ∃ y ∈ G, y ∈ Subgroup.normalizer (torGroup G) ∧ twistMap (σ g) f y = y ∧
      ∃ A : Lattice r ≃ₗ[ℤ] Lattice r,
        (∀ e i j, y.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e) ∧
        (∀ e, StableDegree w (σ g) (A e) ↔ StableDegree w (σ g) e) ∧
        ∀ e, StableDegree w (σ g) e → chi z' (A e) = chi z e := by
  obtain ⟨x,hx,hn,hxe⟩ := dual_normalizer hG hL h hr (σ g) (τ g) (hp g) hf he
  obtain ⟨y,hy,hyn,ht,hm⟩ := rational_match hG hL hg (σ g) (τ g) (hp g) hsG hx hn hxe f hq hpow
  obtain ⟨A,ha,hb⟩ := match_lattice hG hL hx hy hm
  have hi := degree_iff (σ g) f ht ha
  refine ⟨y,hy,hyn,ht,A,ha,hi,fun e hfix => ?_⟩
  exact pinned_character hG hL h hr σ τ g hp hf hsL hpin hx hn hxe hb ((hi e).mpr hfix)

end SatakeData
end
end
