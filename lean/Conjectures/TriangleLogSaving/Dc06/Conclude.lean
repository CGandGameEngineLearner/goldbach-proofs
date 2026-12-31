import Conjectures.TriangleLogSaving.Dc06.Many
import Conjectures.TriangleLogSaving.Dc06.Setup
import Conjectures.TriangleLogSaving.Dc06.Outcome
import Conjectures.TriangleLogSaving.Dc06.Schedule

-- Adapted from our private DB12 Conclude.
-- Adapted from our earlier private DC07 entry and Top endpoint inclusion.
open Finset Filter Real
open scoped Classical
namespace Spill
open Lanes Wdg

variable {K Z N D : ℕ} {X V d δ : ℝ}

private theorem topSub (g : Site K Z N D X V d δ) :
    ends N D ⊆ endpoint N D V δ := by
  intro x hx
  refine mem_filter.mpr ⟨hx,?_⟩
  simp only [ends,fine,mem_filter] at hx
  have h := hx.1.1.2.2
  have hp : V * exp (-δ) < (x.minFac:ℝ) := by
    by_contra! hf
    have hv := g.vp
    have he := pow_le_pow_left₀ (by positivity) hf 3
    rw [g.cube] at he
    exact (not_le.mpr h) (by exact_mod_cast he)
  have hv := g.vp
  have hq : 0 < (x.minFac:ℝ) := (show 0 < V * exp (-δ) by positivity).trans hp
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [div_le_iff₀ hq,mul_comm]
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos δ)] at hp
  exact hp.le

private theorem curve {m : ℕ} {u : ℝ} (g : Env m K Z N D X V d δ u)
    (he : |((endpoint N D V δ).card:ℝ)*log V*log d*log X-sg N*X*(δ+exp (-δ)-1)|
      ≤ u*sg N*X*δ^2) :
    |((ends N D).card:ℝ)*rate X V d - sg N*X*(δ^2/2)| ≤ 2*u*sg N*X*δ^2 := by
  have eq : ends N D = endpoint N D V δ :=
    Subset.antisymm (topSub g.toSite) (fun _ hx => (mem_filter.mp hx).1)
  have h := g.pos
  have ht := g.tiny
  have hd : δ ≤ u := by
    have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := g.mp; omega)
    apply le_of_mul_le_mul_left _ mp
    linarith [g.tinyD, g.inv]
  have hb := Real.exp_bound (x := -δ)
    (by rw [abs_neg,abs_of_nonneg h]; linarith) (by decide : 0 < 3)
  rw [abs_neg,abs_of_nonneg h] at hb
  norm_num [sum_range_succ,Nat.factorial] at hb
  have hu := mul_le_mul_of_nonneg_left hd (sq_nonneg δ)
  have hc : |δ+exp (-δ)-1-δ^2/2| ≤ u*δ^2 := by
    rw [abs_le] at hb ⊢
    constructor <;> linarith only [hb.1,hb.2,hu,pow_nonneg h 3]
  have hx : 0 ≤ X := by rw [← g.prod]; exact mul_nonneg g.vp.le (by linarith [g.gap,g.wide])
  have hp : 0 ≤ sg N * X := mul_nonneg (by linarith [g.one]) hx
  rw [eq,rate,abs_le]
  rw [abs_le] at hc he
  constructor <;> linarith only [he.1,he.2,mul_le_mul_of_nonneg_left hc.1 hp,
    mul_le_mul_of_nonneg_left hc.2 hp]

private theorem tiny {m : ℕ} (hs : 10^12*m^2 ≤ K)
    (hd : (K:ℝ)*δ^2 ≤ 1/10^10) : (m:ℝ)*δ ≤ 1/100 := by
  have h : (10:ℝ)^12*m^2 ≤ K := by exact_mod_cast hs
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg δ)]

theorem conclude (run : ∀ {m b r C J K Z N D : ℕ} {X V d δ u : ℝ} {M : ℕ → ℕ → ℕ}
    {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}, Env m K Z N D X V d δ u → Plan b r m C J M L R x y →
    100*(b:ℝ)*r ≤ m*u → (N:ℝ) ≤ 10^9*(gold N).card*(log Z)^2 →
    |((ends N D).card:ℝ)*rate X V d - sg N*X*(δ^2/2)| ≤ 2*u*sg N*X*δ^2 →
    ∀ ε : ℝ, 200*u ≤ ε/(b:ℝ)^2 → Success b r K N D V δ ε M) :
(open scoped Classical in
∀ b r : ℕ, 1 ≤ b → 1 ≤ r → ∀ M : ℕ → ℕ → ℕ,
 (∀ i < b, (∑ j ∈ Finset.range b, M i j) = r ∧ (∑ j ∈ Finset.range b, M j i) = r) →
∀ H : ℕ, 1 ≤ H → ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
let δ := fun N : ℕ => Real.log ((N:ℝ)/Y)/6
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ (Y:ℝ)*(1+1/L^2) ≤ (N:ℝ) ∧ (K:ℝ)*(δ N)^2 ≤ 1/10^10
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 let D := (2^(K-1)*X-1).sqrt + 1
 let d := Real.sqrt ((2:ℝ)^(K-1)*X)
 let V : ℝ := (X:ℝ)/d
 let B := (F.filter fun x => ¬x.Prime ∧ D < x/x.minFac).card
 let bin := fun p : ℕ => ⌊(b:ℝ)*(Real.log (V/p)/δ N)^2⌋₊
 0 < B ∧ ∃ (t : ℕ) (v : ℕ → ℕ → ℕ), 0 < t ∧ t ≤ (F.filter Nat.Prime).card ∧
 (1-ε)*B ≤ 2*(t:ℝ) ∧
 (∀ j < t, D < v j 0 ∧ D < v j (2*K+1) ∧
  (∀ i ≤ 2*K+1, (v j i).Prime) ∧ (∀ i ∈ Finset.Icc 1 (2*K), v j i ≤ D) ∧
  ∀ i < 2*K+1, v j i * v j (i+1) ∈ F) ∧
 Set.InjOn (fun z : ℕ × ℕ => v z.1 z.2 * v z.1 (z.2+1)) {z | z.1 < t ∧ z.2 < 2*K+1} ∧
 ∀ i < b, ∀ j < b,
  let n := ((Finset.range t).filter fun a => bin (v a 1) = i ∧ bin (v a (2*K)) = j).card
  |2*(n:ℝ)/B - (M i j:ℝ)/(b*r:ℕ)| ≤ ε/(b:ℝ)^2
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H) := by
  classical
  intro b r hb hr M hM H _hH ε hε
  let u := min (1/1000:ℝ) (ε/(b:ℝ)^2/200)
  have hu : 0 < u := by unfold u; positivity
  have heps : 200*u ≤ ε/(b:ℝ)^2 := by
    linarith [show u ≤ ε/(b:ℝ)^2/200 from min_le_right _ _]
  obtain ⟨m,hm⟩ := exists_nat_ge (max ((10^6+1000*b*r:ℕ):ℝ) (100*b*r/u))
  have mp : 10^6+1000*b*r ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have large := (div_le_iff₀ hu).mp ((le_max_right _ _).trans hm)
  have inv : 1 ≤ (m:ℝ)*u := le_trans (by exact_mod_cast (show 1 ≤ 100*b*r by
    exact Nat.succ_le_of_lt (by positivity))) large
  obtain ⟨C,J₀,L₀,R,x,y,plan⟩ := schedule b r m hb hr (by omega) M hM
  obtain ⟨ρ,hρ,hc⟩ := Wdg.cost u hu
  obtain ⟨a,ha⟩ := eventually_atTop.mp (Wdg.enough ρ hρ (H+1) (by omega))
  obtain ⟨s,hs⟩ := eventually_atTop.mp Lanes.setup
  obtain ⟨c,hc'⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    (by decide : 1 < (8:ℕ))).eventually (Lanes.many (H+1) (by omega)))
  refine ⟨a+s+c+10^12*m^2,?_⟩
  intro K hK _hk Y L δ J good
  obtain ⟨ha1,ha2⟩ := ha K (by omega)
  have hP := hc' K (by omega)
  let Bad := (Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧
    ¬∃ Z : ℕ, Y ≤ Z ∧ Z ≤ N ∧ 8*N ≤ 9*Z ∧ Wdg.Nice Z N
  let Few := (Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧
    ¬(N:ℝ) ≤ 10^9*(Lanes.gold N).card*L^2
  have hl : 100 ≤ L := (ha1 Y le_rfl).1
  have lp : 0 < L := by linarith
  have yp : (0:ℝ) < Y := by unfold Y; positivity
  have sub : @Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J ⊆ Bad ∪ Few := by
    intro N hN
    obtain ⟨hj,hbad⟩ := (@Finset.mem_filter ℕ (fun N => ¬good N)
      (fun _ => Classical.propDecidable _) J N).mp hN
    obtain ⟨hi,he,hlo,hup⟩ := mem_filter.mp hj
    apply mem_union.mpr
    by_cases hp : (N:ℝ) ≤ 10^9*(gold N).card*L^2
    · left
      refine mem_filter.mpr ⟨hi,he,?_⟩
      rintro ⟨Z,hy,hz,ht,hn⟩
      obtain ⟨g,_⟩ := hs K (by omega) Z N hy (mem_Ico.mp hi).2 hz ht he hlo hn
      have he' := hc g.toGeo ((ha1 Z hy).2 g.toGeo hn) (δ N) g.pos le_rfl
      have scale : 10^12*m^2 ≤ K := by omega
      have env : Env m K Z N _ _ _ _ (δ N) u :=
        ⟨g,by omega,scale,hu,min_le_left _ _,inv,hup,tiny scale hup⟩
      have hz' : L ≤ log Z := log_le_log yp (by exact_mod_cast hy)
      have hg : (N:ℝ) ≤ 10^9*(gold N).card*(log Z)^2 := hp.trans (by gcongr)
      exact hbad (run env plan large hg (curve env he') ε heps)
    · exact Or.inr (mem_filter.mpr ⟨hi,he,hp⟩)
  change (Bad.card:ℝ) ≤ Y/L^(H+1) at ha2
  change (Few.card:ℝ) ≤ Y/L^(H+1) at hP
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le Bad Few))) ?_
  rw [Nat.cast_add]
  apply le_trans (add_le_add ha2 hP)
  rw [pow_succ]
  field_simp
  nlinarith

end Spill
