import Conjectures.TriangleLogSaving.Eg05.LocalClasses

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Local
open EG05.Uniform

def Common (q : ℕ) (x : Seed) :=
  (q:ℤ) ∣ (lift x).P ∧ (q:ℤ) ∣ (lift x).Q ∧ (q:ℤ) ∣ (lift x).Rr ∧ (q:ℤ) ∣ (lift x).Sg

variable {q k a b c d : ℕ}

lemma common_plan (hp : q.Prime) (hq : 5 ≤ q) :
    Plan q (((q:ℝ)/2)^6) (Common q) := by
  let _ : Fact q.Prime := ⟨hp⟩
  let F := fun z : Oct (ZMod q) => z.P = 0 ∧ z.Q = 0 ∧ z.Rr = 0 ∧ z.Sg = 0
  let f : Six q → Oct (ZMod q) := fun x => form x (link x)
  have hi : Function.Injective f := Function.LeftInverse.injective (g:=back) (fun _ => rfl)
  apply Plan.change (Plan.residues F ((teams q).image f)
    (by rw [card_image_of_injective _ hi]; exact team_count hq) ?_)
  · intro x hx
    simp only [F,residue_lift,Oct.map_P,Oct.map_Q,Oct.map_Rr,Oct.map_Sg] at hx
    simpa only [Common,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] using hx
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact link_ok hx

lemma just_p (hp : q.Prime) (hq : 5 ≤ q) :
    Plan q (((q:ℝ)/2)^7) (fun x => (q:ℤ) ∣ (lift x).P) := by
  let _ : Fact q.Prime := ⟨hp⟩
  let F := fun z : Oct (ZMod q) => z.P = 0
  let f : Six q × ZMod q → Oct (ZMod q) := fun x => form x.1 x.2
  have hi : Function.Injective f :=
    Function.LeftInverse.injective (g:=fun z => (back z,z.c)) (fun _ => rfl)
  let V := teams q ×ˢ atoms q
  have hc : ((q:ℝ)/2)^7 ≤ ↑(V.image f).card := by
    rw [card_image_of_injective _ hi,show V = _ from rfl,card_product,Nat.cast_mul,pow_succ]
    exact mul_le_mul (team_count hq) (atom_count hq) (by positivity) (by positivity)
  apply Plan.change (Plan.residues F (V.image f) hc ?_)
  · intro x hx
    simp only [F,residue_lift,Oct.map_P] at hx
    simpa only [Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] using hx
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact form_ok (mem_product.mp hx).1 (atom_mem.mp (mem_product.mp hx).2)

lemma Plan.turn {B : ℝ} {G : Seed → Prop} (h : Plan q B G) :
    Plan q B (fun x => G (EG05.Uniform.twist x)) := by
  obtain ⟨S,hs,hr,hi,hg⟩ := h
  let f : Seed → Seed := fun z => z.col.tr
  have he (z : Seed) : residue q (EG05.Uniform.twist z) = EG05.Uniform.twist (residue q z) := rfl
  have hf : Function.Injective f :=
    Function.LeftInverse.injective (g:=EG05.Uniform.twist) (fun _ => rfl)
  refine ⟨S.image f,by rw [card_image_of_injective _ hf]; exact hs,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have := hr z hz
    simp only [reduced,all8,f,Oct.tr,Oct.col] at this ⊢
    tauto
  · intro i h₁ j h₂ h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
    exact congrArg f (hi hx hy (congrArg EG05.Uniform.twist h'))
  · intro i h₁ x h'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h₁
    exact hg z hz (EG05.Uniform.twist x) (congrArg EG05.Uniform.twist h')

lemma just_q (hp : q.Prime) (hq : 5 ≤ q) :
    Plan q (((q:ℝ)/2)^7) (fun x => (q:ℤ) ∣ (lift x).Q) := by
  apply (just_p hp hq).turn.change
  intro x hx
  rwa [show lift (EG05.Uniform.twist x) = EG05.Uniform.twist (lift x) by rfl,twist_P] at hx

lemma just_r (hp : q.Prime) (hq : 5 ≤ q) :
    Plan q (((q:ℝ)/2)^7) (fun x => (q:ℤ) ∣ (lift x).Rr) := by
  apply (just_q hp hq).turn.change
  intro x hx
  rwa [show lift (EG05.Uniform.twist x) = EG05.Uniform.twist (lift x) by rfl,twist_Q] at hx

lemma just_s (hp : q.Prime) (hq : 5 ≤ q) :
    Plan q (((q:ℝ)/2)^7) (fun x => (q:ℤ) ∣ (lift x).Sg) := by
  apply (just_r hp hq).turn.change
  intro x hx
  rwa [show lift (EG05.Uniform.twist x) = EG05.Uniform.twist (lift x) by rfl,twist_R] at hx

structure Separate (k a b c d : ℕ) : Prop where
  major : 8 < k
  kp : k.Prime
  ap : a.Prime
  bp : b.Prime
  cp : c.Prime
  dp : d.Prime
  ka : k < a
  ab : a < b
  bc : b < c
  cd : c < d

def combined (k a b c d : ℕ) := 8*k*a*b*c*d
def supply (k a b c d : ℕ) :=
  ((k:ℝ)/2)^6*((a:ℝ)/2)^7*((b:ℝ)/2)^7*((c:ℝ)/2)^7*((d:ℝ)/2)^7

def admissible (k a b c d : ℕ) (x : Seed) :=
  Pattern x ∧ ((a:ℤ)*k) ∣ (lift x).P ∧ ((b:ℤ)*k) ∣ (lift x).Q ∧
  ((c:ℤ)*k) ∣ (lift x).Rr ∧ ((d:ℤ)*k) ∣ (lift x).Sg

lemma prod_dvd {x : ℤ} (h : a.Coprime k) (ha : (a:ℤ) ∣ x) (hk : (k:ℤ) ∣ x) : (a:ℤ)*k ∣ x := by
  simpa only [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast] using!
    h.mul_dvd_of_dvd_of_dvd (a:=x.natAbs)
      (by simpa using Int.natAbs_dvd_natAbs.mpr ha) (by simpa using Int.natAbs_dvd_natAbs.mpr hk)

theorem Separate.plan (h : Separate k a b c d) :
    Plan (combined k a b c d) (supply k a b c d) (admissible k a b c d) := by
  obtain ⟨h₀,hk,ha,hb,hc,hd,o₁,o₂,o₃,o₄⟩ := h
  have minor {m : ℕ} (hp : m.Prime) (hm : 8 < m) : Nat.Coprime 8 m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hm)).symm
  have pp {i j : ℕ} (p : i.Prime) (r : j.Prime) (h : i < j) : Nat.Coprime i j :=
    (Nat.coprime_primes p r).mpr h.ne
  have p := pattern_plan.combine (common_plan hk (by omega)) (minor hk h₀) (by positivity)
  rw [one_mul] at p
  have a₀ := p.combine (just_p ha (by omega))
    ((minor ha (by omega)).mul_left (pp hk ha o₁)) (by positivity)
  have b₀ := a₀.combine (just_q hb (by omega))
    (((minor hb (by omega)).mul_left (pp hk hb (by omega))).mul_left
      (pp ha hb o₂)) (by positivity)
  have c₀ := b₀.combine (just_r hc (by omega))
    ((((minor hc (by omega)).mul_left (pp hk hc (by omega))).mul_left
      (pp ha hc (by omega))).mul_left (pp hb hc o₃)) (by positivity)
  have d₀ := c₀.combine (just_s hd (by omega))
    (((((minor hd (by omega)).mul_left (pp hk hd (by omega))).mul_left
      (pp ha hd (by omega))).mul_left (pp hb hd (by omega))).mul_left
      (pp hc hd o₄)) (by positivity)
  apply d₀.change
  rintro x ⟨⟨⟨⟨⟨ht,hp,hq,hr,hs⟩,ia⟩,ib⟩,ic⟩,id⟩
  exact ⟨ht,prod_dvd (pp hk ha o₁).symm ia hp,prod_dvd (pp hk hb (by omega)).symm ib hq,
    prod_dvd (pp hk hc (by omega)).symm ic hr,prod_dvd (pp hk hd (by omega)).symm id hs⟩

end EG05.Local
end
