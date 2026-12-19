import Conjectures.Goldbach.F8Direct.ApproxEndpoint
import Conjectures.Goldbach.F8Direct.EMEndpointCorrections
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk0
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk1
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk2
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk3
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk4
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk5
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk6
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk7
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk8
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk9
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk10
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk11
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk12
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk13
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk14
import Conjectures.Goldbach.F8Direct.FixedEndpointChunk15

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul
noncomputable section

private theorem finite_eq_sixteen_chunks :
    EM10.finiteCharacter (1 / 2) =
      ((((blockValue 0 25 + blockValue 25 25) + (blockValue 50 25 + blockValue 75 25)) + ((blockValue 100 25 + blockValue 125 25) + (blockValue 150 25 + blockValue 175 25))) + (((blockValue 200 25 + blockValue 225 25) + (blockValue 250 25 + blockValue 275 25)) + ((blockValue 300 25 + blockValue 325 25) + (blockValue 350 25 + blockValue 375 25)))) := by
  rw [finite_eq_block]
  rw [block_append 200 200 0, block_append 100 100 0, block_append 50 50 0, block_append 25 25 0, block_append 25 25 50, block_append 50 50 100, block_append 25 25 100, block_append 25 25 150, block_append 100 100 200, block_append 50 50 200, block_append 25 25 200, block_append 25 25 250, block_append 50 50 300, block_append 25 25 300, block_append 25 25 350]

theorem finite_encloses_fast :
    Encloses (boxAdd (boxAdd (boxAdd (boxAdd (chunkBox0) (chunkBox1)) (boxAdd (chunkBox2) (chunkBox3))) (boxAdd (boxAdd (chunkBox4) (chunkBox5)) (boxAdd (chunkBox6) (chunkBox7)))) (boxAdd (boxAdd (boxAdd (chunkBox8) (chunkBox9)) (boxAdd (chunkBox10) (chunkBox11))) (boxAdd (boxAdd (chunkBox12) (chunkBox13)) (boxAdd (chunkBox14) (chunkBox15)))))
      (EM10.finiteCharacter (1 / 2)) := by
  rw [finite_eq_sixteen_chunks]
  exact box_add_sound (box_add_sound (box_add_sound (box_add_sound (chunk0_encloses) (chunk1_encloses)) (box_add_sound (chunk2_encloses) (chunk3_encloses))) (box_add_sound (box_add_sound (chunk4_encloses) (chunk5_encloses)) (box_add_sound (chunk6_encloses) (chunk7_encloses)))) (box_add_sound (box_add_sound (box_add_sound (chunk8_encloses) (chunk9_encloses)) (box_add_sound (chunk10_encloses) (chunk11_encloses))) (box_add_sound (box_add_sound (chunk12_encloses) (chunk13_encloses)) (box_add_sound (chunk14_encloses) (chunk15_encloses))))

def q1Box : Box := ⟨⟨140753536786223, 140753536786224⟩, ⟨-46930316277632, -46930316277631⟩⟩
def q2Box : Box := ⟨⟨140753323316113, 140753323316114⟩, ⟨-47092826241038, -47092826241037⟩⟩

theorem q1_encloses : Encloses q1Box (EM10.horizontalCorrection (1 / 3) (1 / 2)) := by
  rw [EM10.correction1_exact]
  constructor
  · have hre : EM10.endpointCorrection1.re =
        ((3148390528688097336116123281540139656629307 : Int) : ℝ) / ((6296063111255822930472499680134476635832320 : Int) : ℝ) := by
      unfold EM10.endpointCorrection1
      norm_num [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    rw [hre]
    exact rational_sound (by decide : (0 : Int) < 6296063111255822930472499680134476635832320) (by decide) (by decide)
  · have him : EM10.endpointCorrection1.im =
        ((-13121780689358567913191341897983631877165 : Int) : ℝ) / ((78700788890697786630906246001680957947904 : Int) : ℝ) := by
      unfold EM10.endpointCorrection1
      norm_num [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [him]
    exact rational_sound (by decide : (0 : Int) < 78700788890697786630906246001680957947904) (by decide) (by decide)

theorem q2_encloses : Encloses q2Box (EM10.horizontalCorrection (2 / 3) (1 / 2)) := by
  rw [EM10.correction2_exact]
  constructor
  · have hre : EM10.endpointCorrection2.re =
        ((3172057717372046551339405771338258048793843 : Int) : ℝ) / ((6343401712206230849245529060278150197411840 : Int) : ℝ) := by
      unfold EM10.endpointCorrection2
      norm_num [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    rw [hre]
    exact rational_sound (by decide : (0 : Int) < 6343401712206230849245529060278150197411840) (by decide) (by decide)
  · have him : EM10.endpointCorrection2.im =
        ((-13266219883069290363829133204122688456885 : Int) : ℝ) / ((79292521402577885615569113253476877467648 : Int) : ℝ) := by
      unfold EM10.endpointCorrection2
      norm_num [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [him]
    exact rational_sound (by decide : (0 : Int) < 79292521402577885615569113253476877467648) (by decide) (by decide)

def endpointBox : Box :=
  boxSub (boxAdd (boxAdd (boxAdd (boxAdd (boxAdd (chunkBox0) (chunkBox1)) (boxAdd (chunkBox2) (chunkBox3))) (boxAdd (boxAdd (chunkBox4) (chunkBox5)) (boxAdd (chunkBox6) (chunkBox7)))) (boxAdd (boxAdd (boxAdd (chunkBox8) (chunkBox9)) (boxAdd (chunkBox10) (chunkBox11))) (boxAdd (boxAdd (chunkBox12) (chunkBox13)) (boxAdd (chunkBox14) (chunkBox15))))) (boxMulE powerBox1201 q1Box))
    (boxMulE powerBox1202 q2Box)

theorem endpoint_encloses : Encloses endpointBox ApproxEndpoint.approximation := by
  unfold ApproxEndpoint.approximation endpointBox
  have hline : EM10.integerCharacterApprox ((1 / 2 : ℂ) + 1000 * Complex.I) =
      EM10.finiteCharacter (1 / 2) + EM10.horizontalTail 1 (1 / 2) - EM10.horizontalTail 2 (1 / 2) := by
    have hcast : ((1 / 2 : ℂ) + 1000 * Complex.I) = (((1 / 2 : ℝ) : ℂ) + 1000 * Complex.I) := by norm_num
    rw [hcast, EM10.integerCharacterApprox_on_line (1 / 2)]
  rw [hline]
  have ht1 : EM10.horizontalTail 1 (1 / 2) =
      value 1201 * EM10.horizontalCorrection (1 / 3) (1 / 2) := by
    unfold EM10.horizontalTail value
    norm_num
  have ht2 : EM10.horizontalTail 2 (1 / 2) =
      value 1202 * EM10.horizontalCorrection (2 / 3) (1 / 2) := by
    unfold EM10.horizontalTail value
    norm_num
  rw [ht1, ht2]
  exact box_sub_sound (box_add_sound finite_encloses_fast (box_mulE_sound power1201 q1_encloses))
    (box_mulE_sound power1202 q2_encloses)

theorem endpoint_box :
    31 / 100 ≤ ApproxEndpoint.approximation.re ∧
      ApproxEndpoint.approximation.re ≤ 35 / 100 ∧
      39 / 100 ≤ ApproxEndpoint.approximation.im ∧
      ApproxEndpoint.approximation.im ≤ 43 / 100 := by
  have he := endpoint_encloses
  have hs : (0 : ℝ) < (FixedConstants.scale : ℝ) := by exact_mod_cast FixedConstants.scale_pos
  have hre_lo : (31 : Int) * FixedConstants.scale ≤ 100 * endpointBox.re.lo := by decide
  have hre_hi : 100 * endpointBox.re.hi ≤ (35 : Int) * FixedConstants.scale := by decide
  have him_lo : (39 : Int) * FixedConstants.scale ≤ 100 * endpointBox.im.lo := by decide
  have him_hi : 100 * endpointBox.im.hi ≤ (43 : Int) * FixedConstants.scale := by decide
  have r1 : (31 : ℝ) * (FixedConstants.scale : ℝ) ≤ 100 * (endpointBox.re.lo : ℝ) := by exact_mod_cast hre_lo
  have r2 : 100 * (endpointBox.re.hi : ℝ) ≤ (35 : ℝ) * (FixedConstants.scale : ℝ) := by exact_mod_cast hre_hi
  have i1 : (39 : ℝ) * (FixedConstants.scale : ℝ) ≤ 100 * (endpointBox.im.lo : ℝ) := by exact_mod_cast him_lo
  have i2 : 100 * (endpointBox.im.hi : ℝ) ≤ (43 : ℝ) * (FixedConstants.scale : ℝ) := by exact_mod_cast him_hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlo100 : 100 * (endpointBox.re.lo : ℝ) ≤ 100 * ((FixedConstants.scale : ℝ) * ApproxEndpoint.approximation.re) :=
      mul_le_mul_of_nonneg_left he.1.1 (by norm_num)
    have hscaled : (FixedConstants.scale : ℝ) * 31 ≤ (FixedConstants.scale : ℝ) * (100 * ApproxEndpoint.approximation.re) := by
      calc
        _ = 31 * (FixedConstants.scale : ℝ) := by ring
        _ ≤ 100 * (endpointBox.re.lo : ℝ) := r1
        _ ≤ 100 * ((FixedConstants.scale : ℝ) * ApproxEndpoint.approximation.re) := hlo100
        _ = (FixedConstants.scale : ℝ) * (100 * ApproxEndpoint.approximation.re) := by ring
    have hraw : (31 : ℝ) ≤ 100 * ApproxEndpoint.approximation.re :=
      le_of_mul_le_mul_left hscaled hs
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).2 (by simpa [mul_comm] using hraw)
  · have hhi100 : 100 * ((FixedConstants.scale : ℝ) * ApproxEndpoint.approximation.re) ≤ 100 * (endpointBox.re.hi : ℝ) :=
      mul_le_mul_of_nonneg_left he.1.2 (by norm_num)
    have hscaled : (FixedConstants.scale : ℝ) * (100 * ApproxEndpoint.approximation.re) ≤ (FixedConstants.scale : ℝ) * 35 := by
      calc
        _ = 100 * ((FixedConstants.scale : ℝ) * ApproxEndpoint.approximation.re) := by ring
        _ ≤ 100 * (endpointBox.re.hi : ℝ) := hhi100
        _ ≤ 35 * (FixedConstants.scale : ℝ) := r2
        _ = (FixedConstants.scale : ℝ) * 35 := by ring
    have hraw : 100 * ApproxEndpoint.approximation.re ≤ (35 : ℝ) :=
      le_of_mul_le_mul_left hscaled hs
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2 (by simpa [mul_comm] using hraw)
  · have hlo100 : 100 * (endpointBox.im.lo : ℝ) ≤ 100 * ((FixedConstants.scale : ℝ) * ApproxEndpoint.approximation.im) :=
      mul_le_mul_of_nonneg_left he.2.1 (by norm_num)
    have hscaled : (FixedConstants.scale : ℝ) * 39 ≤ (FixedConstants.scale : ℝ) * (100 * ApproxEndpoint.approximation.im) := by
      calc
        _ = 39 * (FixedConstants.scale : ℝ) := by ring
        _ ≤ 100 * (endpointBox.im.lo : ℝ) := i1
        _ ≤ 100 * ((FixedConstants.scale : ℝ) * ApproxEndpoint.approximation.im) := hlo100
        _ = (FixedConstants.scale : ℝ) * (100 * ApproxEndpoint.approximation.im) := by ring
    have hraw : (39 : ℝ) ≤ 100 * ApproxEndpoint.approximation.im :=
      le_of_mul_le_mul_left hscaled hs
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).2 (by simpa [mul_comm] using hraw)
  · have hhi100 : 100 * ((FixedConstants.scale : ℝ) * ApproxEndpoint.approximation.im) ≤ 100 * (endpointBox.im.hi : ℝ) :=
      mul_le_mul_of_nonneg_left he.2.2 (by norm_num)
    have hscaled : (FixedConstants.scale : ℝ) * (100 * ApproxEndpoint.approximation.im) ≤ (FixedConstants.scale : ℝ) * 43 := by
      calc
        _ = 100 * ((FixedConstants.scale : ℝ) * ApproxEndpoint.approximation.im) := by ring
        _ ≤ 100 * (endpointBox.im.hi : ℝ) := hhi100
        _ ≤ 43 * (FixedConstants.scale : ℝ) := i2
        _ = (FixedConstants.scale : ℝ) * 43 := by ring
    have hraw : 100 * ApproxEndpoint.approximation.im ≤ (43 : ℝ) :=
      le_of_mul_le_mul_left hscaled hs
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2 (by simpa [mul_comm] using hraw)

end
end F8Direct.FixedEndpoint
