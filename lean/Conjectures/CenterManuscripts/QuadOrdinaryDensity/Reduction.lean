import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Proofs
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Mix
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Correct
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Reserve

/- Apache-2.0. From finite integer enclosures to the real density. -/
namespace OrdinaryQ
open Filter Topology

def Cert (D : List ℕ) (l u : ℕ) :=
  ∃ (L : List ℕ) (plan : Guide), (initial D).toFinset = (spanD L).toFinset ∧
    run tables 9 plan L (initial D).length 0 reserveN = (l,u)

def L1 : List ℕ := [1]
def L4 : List ℕ := [1,2,4]
def L16 : List ℕ := [1,2,4,8,16]
def L32 : List ℕ := [1,2,4,8,16,32]

theorem certify (s : Sample) {L : List ℕ} {l u : ℕ} (hc : Cert L l u)
    {B : ℕ} (hb : B ∣ 32) (hl : L.toFinset = B.divisors ∧ L.length = B.divisors.card)
    (i j : ℕ) (hij : i ≤ j) :
    let w := 1/(2:ℝ)^i-1/(2:ℝ)^j
    let x := mass s (good B (band (2^i) (2^j)))
    w*l ≤ x*unitN ∧ x*unitN ≤ w*u := by
  have hb0 : 0 < B := Nat.pos_of_dvd_of_pos hb (by decide)
  have hm : Marked B {2} 0 := by
    intro p hp ho
    have hn : ¬ p ∣ B := fun h => by
      have hd := hp.dvd_of_dvd_pow (show p ∣ 2^5 from dvd_trans h hb)
      exact (not_le_of_gt ho) (Nat.le_of_dvd (by decide : 0 < 2) hd)
    simp [hn,ne_of_gt ho]
  have ht := table_init (B:=B) (L:=L) (fun d => by
    rw [← List.mem_toFinset,hl.1,Nat.mem_divisors]
    simp [hb0.ne']) hl.2
  have h := band_state hb0 i j hij
  obtain ⟨A,plan,heq,hval⟩ := hc
  have hx : Matches (initial L) A := by
    intro d
    rw [← List.mem_toFinset,heq,List.mem_toFinset]
  have H := run_ok s 9 plan h hm reserveN_ok ht hx
  rw [hval] at H
  exact H

def Evidence :=
  Cert L1 16704763831356542000 16704773489450689758 ∧
  Cert L4 17965250617469813958 17965561389293639003 ∧
  Cert L16 18532817520054076294 18533745993998545787 ∧
  Cert L32 18565567837273005646 18567593131482192283

theorem checkedEvidence : Evidence :=
  ⟨⟨[3, 3],plan1,by decide +kernel,check1⟩,
   ⟨[3, 3, 2, 2],plan4,by decide +kernel,check4⟩,
   ⟨[3, 3, 2, 2, 2, 2],plan16,by decide +kernel,check16⟩,
   ⟨[3, 3, 2, 2, 2, 2, 2],plan32,by decide +kernel,check32⟩⟩

set_option maxHeartbeats 2000000 in
theorem reduced (crit : Criterion) (hc : Evidence) : ∃ d : ℝ, 0.09085617 < d ∧ d < 0.09085663 ∧
    Tendsto (freq V) atTop (𝓝 d) := by
  let s : Sample := ⟨Ultrafilter.of (atTop : Filter ℕ),Ultrafilter.of_le _⟩
  have h1 := certify s hc.1 (B:=1) (by decide) (by decide +kernel) 1 4 (by decide)
  have h4 := certify s hc.2.1 (B:=4) (by decide) (by decide +kernel) 4 5 (by decide)
  have h16 := certify s hc.2.2.1 (B:=16) (by decide) (by decide +kernel) 5 6 (by decide)
  have h32 := certify s hc.2.2.2 (B:=32) (by decide) (by decide +kernel) 6 7 (by decide)
  refine ⟨mass s V,?_,?_,?_⟩
  · rw [mixture crit]
    norm_num [unitN] at h1 h4 h16 h32
    linarith
  · rw [mixture crit]
    norm_num [unitN] at h1 h4 h16 h32
    linarith
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  rw [unique_mass crit s ⟨u,hu⟩]
  exact mass_lim ⟨u,hu⟩ V

end OrdinaryQ
