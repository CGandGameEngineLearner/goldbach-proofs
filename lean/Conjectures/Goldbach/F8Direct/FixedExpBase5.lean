import Conjectures.Goldbach.F8Direct.FixedExpKernel
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs15
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs16
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs17
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs18

namespace F8Direct.FixedExpBase
open FixedPoint FixedExp

theorem expBase751 : Contains FixedConstants.scale ⟨260459910028978, 260459910132623⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (751 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241013839045590, 241013839237404⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (751 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log751 (by decide :
    checkBase ⟨1863760000772650, 1863760002461514⟩ ⟨260459910028978, 260459910132623⟩ ⟨241013839045590, 241013839237404⟩ = true)

theorem expBase752 : Contains FixedConstants.scale ⟨260455848472558, 260455848625140⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (752 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241006322467143, 241006322749520⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (752 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log752 (by decide :
    checkBase ⟨1864134549443266, 1864134555635732⟩ ⟨260455848472558, 260455848625140⟩ ⟨241006322467143, 241006322749520⟩ = true)

theorem expBase754 : Contains FixedConstants.scale ⟨260447741787977, 260447741916347⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (754 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240991320063900, 240991320301462⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (754 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log754 (by decide :
    checkBase ⟨1864882160507444, 1864882164448112⟩ ⟨260447741787977, 260447741916347⟩ ⟨240991320063900, 240991320301462⟩ = true)

theorem expBase755 : Contains FixedConstants.scale ⟨260443696600482, 260443696716136⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (755 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240983834128357, 240983834342383⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (755 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log755 (by decide :
    checkBase ⟨1865255222753105, 1865255225511577⟩ ⟨260443696600482, 260443696716136⟩ ⟨240983834128357, 240983834342383⟩ = true)

theorem expBase757 : Contains FixedConstants.scale ⟨260435622455174, 260435622559434⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (757 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240968892639209, 240968892832143⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (757 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log757 (by decide :
    checkBase ⟨1865999866517980, 1865999868206844⟩ ⟨260435622455174, 260435622559434⟩ ⟨240968892639209, 240968892832143⟩ = true)

theorem expBase758 : Contains FixedConstants.scale ⟨260431593463110, 260431593579681⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (758 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240961437021292, 240961437237005⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (758 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log758 (by decide :
    checkBase ⟨1866371450136620, 1866371452951384⟩ ⟨260431593463110, 260431593579681⟩ ⟨240961437021292, 240961437237005⟩ = true)

theorem expBase760 : Contains FixedConstants.scale ⟨260423551580919, 260423551733706⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (760 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240946555926838, 240946556209559⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (760 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log760 (by decide :
    checkBase ⟨1867113148448255, 1867113154584427⟩ ⟨260423551580919, 260423551733706⟩ ⟨240946555926838, 240946556209559⟩ = true)

theorem expBase761 : Contains FixedConstants.scale ⟨260419538698388, 260419538803058⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (761 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240939130463435, 240939130657117⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (761 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log761 (by decide :
    checkBase ⟨1867483269037882, 1867483270726746⟩ ⟨260419538698388, 260419538803058⟩ ⟨240939130463435, 240939130657117⟩ = true)

theorem expBase763 : Contains FixedConstants.scale ⟨260411528859309, 260411528976391⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (763 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240924309348296, 240924309564938⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (763 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log763 (by decide :
    checkBase ⟨1868222048364798, 1868222051179566⟩ ⟨260411528859309, 260411528976391⟩ ⟨240924309348296, 240924309564938⟩ = true)

theorem expBase764 : Contains FixedConstants.scale ⟨260407531898781, 260407532028171⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (764 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240916913688290, 240916913927702⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (764 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log764 (by decide :
    checkBase ⟨1868590711871774, 1868590715812438⟩ ⟨260407531898781, 260407532028171⟩ ⟨240916913688290, 240916913927702⟩ = true)

theorem expBase766 : Contains FixedConstants.scale ⟨260399553850416, 260399553967803⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (766 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240902152077267, 240902152294463⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (766 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log766 (by decide :
    checkBase ⟨1869326595145860, 1869326597960624⟩ ⟨260399553850416, 260399553967803⟩ ⟨240902152077267, 240902152294463⟩ = true)

theorem expBase767 : Contains FixedConstants.scale ⟨260395572722625, 260395572840114⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (767 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240894786051427, 240894786268808⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (767 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log767 (by decide :
    checkBase ⟨1869693816302086, 1869693819116854⟩ ⟨260395572722625, 260395572840114⟩ ⟨240894786051427, 240894786268808⟩ = true)

theorem expBase769 : Contains FixedConstants.scale ⟨260387626203048, 260387626308536⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (769 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240880083451807, 240880083646978⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (769 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log769 (by decide :
    checkBase ⟨1870426825031564, 1870426826720430⟩ ⟨260387626203048, 260387626308536⟩ ⟨240880083451807, 240880083646978⟩ = true)

theorem expBase770 : Contains FixedConstants.scale ⟨260383660759301, 260383660901506⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (770 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240872746781003, 240872747044103⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (770 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log770 (by decide :
    checkBase ⟨1870792612850606, 1870792617917178⟩ ⟨260383660759301, 260383660901506⟩ ⟨240872746781003, 240872747044103⟩ = true)

theorem expBase772 : Contains FixedConstants.scale ⟨260375745521872, 260375745652075⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (772 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240858102728476, 240858102969363⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (772 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log772 (by decide :
    checkBase ⟨1871522769391538, 1871522773332204⟩ ⟨260375745521872, 260375745652075⟩ ⟨240858102728476, 240858102969363⟩ = true)

theorem expBase773 : Contains FixedConstants.scale ⟨260371795688602, 260371795794497⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (773 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240850795272632, 240850795468544⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (773 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log773 (by decide :
    checkBase ⟨1871887139470190, 1871887141159056⟩ ⟨260371795688602, 260371795794497⟩ ⟨240850795272632, 240850795468544⟩ = true)

theorem expBase775 : Contains FixedConstants.scale ⟨260363911471116, 260363911601014⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (775 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240836209274203, 240836209514515⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (775 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log775 (by decide :
    checkBase ⟨1872614464298593, 1872614468182969⟩ ⟨260363911471116, 260363911601014⟩ ⟨240836209274203, 240836209514515⟩ = true)

theorem expBase776 : Contains FixedConstants.scale ⟨260359977077818, 260359977220633⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (776 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240828930713952, 240828930978156⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (776 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log776 (by decide :
    checkBase ⟨1872977423108502, 1872977428175066⟩ ⟨260359977077818, 260359977220633⟩ ⟨240828930713952, 240828930978156⟩ = true)

theorem expBase778 : Contains FixedConstants.scale ⟨260352123681454, 260352123800063⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (778 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240814402394005, 240814402613422⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (778 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log778 (by decide :
    checkBase ⟨1873701941948964, 1873701944763728⟩ ⟨260352123681454, 260352123800063⟩ ⟨240814402394005, 240814402613422⟩ = true)

theorem expBase779 : Contains FixedConstants.scale ⟨260348204633605, 260348204751706⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (779 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240807152550606, 240807152769081⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (779 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log779 (by decide :
    checkBase ⟨1874063502690853, 1874063505449325⟩ ⟨260348204633605, 260348204751706⟩ ⟨240807152550606, 240807152769081⟩ = true)

theorem expBase781 : Contains FixedConstants.scale ⟨260340381783322, 260340381902236⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (781 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240792681392626, 240792681612597⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (781 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log781 (by decide :
    checkBase ⟨1874785233780536, 1874785236595304⟩ ⟨260340381783322, 260340381902236⟩ ⟨240792681392626, 240792681612597⟩ = true)

theorem expBase782 : Contains FixedConstants.scale ⟨260336477949480, 260336478080698⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (782 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240785460019097, 240785460261825⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (782 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log782 (by decide :
    checkBase ⟨1875145405970880, 1875145409911548⟩ ⟨260336477949480, 260336478080698⟩ ⟨240785460019097, 240785460261825⟩ = true)

theorem expBase784 : Contains FixedConstants.scale ⟨260328685404564, 260328685572593⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (784 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240771045570186, 240771045880998⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (784 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log784 (by decide :
    checkBase ⟨1875864370128006, 1875864377446374⟩ ⟨260328685404564, 260328685572593⟩ ⟨240771045570186, 240771045880998⟩ = true)

theorem expBase785 : Contains FixedConstants.scale ⟨260324796704616, 260324796823325⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (785 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240763852514545, 240763852734125⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (785 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log785 (by decide :
    checkBase ⟨1876223167838541, 1876223170597013⟩ ⟨260324796704616, 260324796823325⟩ ⟨240763852514545, 240763852734125⟩ = true)

theorem expBase787 : Contains FixedConstants.scale ⟨260317034274146, 260317034381465⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (787 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240749494414014, 240749494612519⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (787 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log787 (by decide :
    checkBase ⟨1876939390074116, 1876939391762980⟩ ⟨260317034274146, 260317034381465⟩ ⟨240749494414014, 240749494612519⟩ = true)

theorem expBase788 : Contains FixedConstants.scale ⟨260313160524753, 260313160656579⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (788 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240742329333392, 240742329577223⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (788 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log788 (by decide :
    checkBase ⟨1877296817538090, 1877296821478754⟩ ⟨260313160524753, 260313160656579⟩ ⟨240742329333392, 240742329577223⟩ = true)

theorem expBase790 : Contains FixedConstants.scale ⟨260305427948994, 260305428080412⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (790 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240728027093371, 240728027336440⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (790 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log790 (by decide :
    checkBase ⟨1878010315988571, 1878010319872943⟩ ⟨260305427948994, 260305428080412⟩ ⟨240728027093371, 240728027336440⟩ = true)

theorem expBase791 : Contains FixedConstants.scale ⟨260301569090647, 260301569210574⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (791 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240720889874001, 240720890095813⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (791 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log791 (by decide :
    checkBase ⟨1878366388647058, 1878366391461826⟩ ⟨260301569090647, 260301569210574⟩ ⟨240720889874001, 240720890095813⟩ = true)

theorem expBase793 : Contains FixedConstants.scale ⟨260293866147264, 260293866267394⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (793 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240706643075902, 240706643298083⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (793 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log793 (by decide :
    checkBase ⟨1879077184420522, 1879077187235290⟩ ⟨260293866147264, 260293866267394⟩ ⟨240706643075902, 240706643298083⟩ = true)

theorem expBase794 : Contains FixedConstants.scale ⟨260290022043036, 260290022163267⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (794 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240699533460870, 240699533683234⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (794 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log794 (by decide :
    checkBase ⟨1879431910336132, 1879431913150896⟩ ⟨260290022043036, 260290022163267⟩ ⟨240699533460870, 240699533683234⟩ = true)

theorem expBase796 : Contains FixedConstants.scale ⟨260282348501281, 260282348633914⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (796 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240685341670649, 240685341915944⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (796 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log796 (by decide :
    checkBase ⟨1880140023295588, 1880140027236254⟩ ⟨260282348501281, 260282348633914⟩ ⟨240685341670649, 240685341915944⟩ = true)

theorem expBase797 : Contains FixedConstants.scale ⟨260278519057342, 260278519165676⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (797 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240678259482802, 240678259683155⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (797 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log797 (by decide :
    checkBase ⟨1880493414269174, 1880493415958038⟩ ⟨260278519057342, 260278519165676⟩ ⟨240678259482802, 240678259683155⟩ = true)

theorem expBase799 : Contains FixedConstants.scale ⟨260270874700901, 260270874821637⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (799 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240664122293211, 240664122516493⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (799 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log799 (by decide :
    checkBase ⟨1881198865145986, 1881198867960756⟩ ⟨260270874700901, 260270874821637⟩ ⟨240664122293211, 240664122516493⟩ = true)

theorem expBase800 : Contains FixedConstants.scale ⟨260267059752090, 260267059933317⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (800 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240657067223530, 240657067558676⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (800 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log800 (by decide :
    checkBase ⟨1881550926165487, 1881550934553459⟩ ⟨260267059752090, 260267059933317⟩ ⟨240657067223530, 240657067558676⟩ = true)

theorem expBase802 : Contains FixedConstants.scale ⟨260259444397395, 260259444518433⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (802 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240642984287975, 240642984511806⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (802 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log802 (by decide :
    checkBase ⟨1882253738247302, 1882253741062068⟩ ⟨260259444397395, 260259444518433⟩ ⟨240642984287975, 240642984511806⟩ = true)

theorem expBase803 : Contains FixedConstants.scale ⟨260255643906818, 260255644027957⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (803 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240635956264698, 240635956488713⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (803 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log803 (by decide :
    checkBase ⟨1882604485940606, 1882604488755374⟩ ⟨260255643906818, 260255644027957⟩ ⟨240635956264698, 240635956488713⟩ = true)

theorem expBase805 : Contains FixedConstants.scale ⟨260248057263951, 260248057397490⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (805 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240621927040012, 240621927286950⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (805 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log805 (by decide :
    checkBase ⟨1883304672237160, 1883304676177832⟩ ⟨260248057263951, 260248057397490⟩ ⟨240621927040012, 240621927286950⟩ = true)

theorem expBase806 : Contains FixedConstants.scale ⟨260244271093638, 260244271227278⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (806 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240614925804503, 240614926051624⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (806 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log806 (by decide :
    checkBase ⟨1883654113591258, 1883654117531926⟩ ⟨260244271093638, 260244271227278⟩ ⟨240614925804503, 240614926051624⟩ = true)

theorem expBase808 : Contains FixedConstants.scale ⟨260236712983676, 260236713129716⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (808 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240600949952878, 240600950222920⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (808 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log808 (by decide :
    checkBase ⟨1884351696970796, 1884351702037360⟩ ⟨260236712983676, 260236713129716⟩ ⟨240600949952878, 240600950222920⟩ = true)

theorem expBase809 : Contains FixedConstants.scale ⟨260232941044832, 260232941154376⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (809 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240593975337485, 240593975540041⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (809 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log809 (by decide :
    checkBase ⟨1884699843387654, 1884699845076518⟩ ⟨260232941044832, 260232941154376⟩ ⟨240593975337485, 240593975540041⟩ = true)

theorem expBase811 : Contains FixedConstants.scale ⟨260225411261402, 260225411371149⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (811 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240580052470441, 240580052673365⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (811 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log811 (by decide :
    checkBase ⟨1885394843683240, 1885394845372104⟩ ⟨260225411261402, 260225411371149⟩ ⟨240580052470441, 240580052673365⟩ = true)

theorem expBase812 : Contains FixedConstants.scale ⟨260221653393459, 260221653539901⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (812 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240573104174847, 240573104445618⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (812 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log812 (by decide :
    checkBase ⟨1885741699680530, 1885741704747098⟩ ⟨260221653393459, 260221653539901⟩ ⟨240573104174847, 240573104445618⟩ = true)

theorem expBase814 : Contains FixedConstants.scale ⟨260214151726190, 260214151860634⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (814 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240559233896606, 240559234145185⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (814 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log814 (by decide :
    checkBase ⟨1886434135973190, 1886434139913860⟩ ⟨260214151726190, 260214151860634⟩ ⟨240559233896606, 240559234145185⟩ = true)

theorem expBase815 : Contains FixedConstants.scale ⟨260210407886055, 260210408007791⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (815 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240552311837757, 240552312062836⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (815 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log815 (by decide :
    checkBase ⟨1886779716676715, 1886779719435189⟩ ⟨260210407886055, 260210408007791⟩ ⟨240552311837757, 240552312062836⟩ = true)

theorem expBase817 : Contains FixedConstants.scale ⟨260202934114527, 260202934237075⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (817 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240538493734053, 240538493960627⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (817 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log817 (by decide :
    checkBase ⟨1887469606670894, 1887469609485662⟩ ⟨260202934114527, 260202934237075⟩ ⟨240538493734053, 240538493960627⟩ = true)

theorem expBase818 : Contains FixedConstants.scale ⟨260199204167754, 260199204290401⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (818 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240531597660025, 240531597886779⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (818 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log818 (by decide :
    checkBase ⟨1887813918583246, 1887813921398010⟩ ⟨260199204167754, 260199204290401⟩ ⟨240531597660025, 240531597886779⟩ = true)

theorem expBase820 : Contains FixedConstants.scale ⟨260191758081639, 260191758228270⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (820 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240517831335346, 240517831606435⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (820 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log820 (by decide :
    checkBase ⟨1888501280408085, 1888501285418357⟩ ⟨260191758081639, 260191758228270⟩ ⟨240517831335346, 240517831606435⟩ = true)

theorem expBase821 : Contains FixedConstants.scale ⟨260188041949908, 260188042060660⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (821 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240510961098035, 240510961302789⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (821 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log821 (by decide :
    checkBase ⟨1888844335098800, 1888844336787664⟩ ⟨260188041949908, 260188042060660⟩ ⟨240510961098035, 240510961302789⟩ = true)

theorem expBase823 : Contains FixedConstants.scale ⟨260180623369044, 260180623479997⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (823 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240497246212727, 240497246417846⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (823 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log823 (by decide :
    checkBase ⟨1889529189394588, 1889529191083452⟩ ⟨260180623369044, 260180623479997⟩ ⟨240497246212727, 240497246417846⟩ = true)

theorem expBase824 : Contains FixedConstants.scale ⟨260176920897267, 260176921044908⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (824 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240490401522147, 240490401795087⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (824 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log824 (by decide :
    checkBase ⟨1889870990998146, 1889870996064712⟩ ⟨260176920897267, 260176921044908⟩ ⟨240490401522147, 240490401795087⟩ = true)

theorem expBase826 : Contains FixedConstants.scale ⟨260169529614736, 260169529750381⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (826 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240476737687178, 240476737937934⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (826 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log826 (by decide :
    checkBase ⟨1890553355475172, 1890553359415840⟩ ⟨260169529614736, 260169529750381⟩ ⟨240476737687178, 240476737937934⟩ = true)

theorem expBase827 : Contains FixedConstants.scale ⟨260165840769682, 260165840881037⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (827 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240469918478664, 240469918684515⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (827 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log827 (by decide :
    checkBase ⟨1890893919227882, 1890893920916746⟩ ⟨260165840769682, 260165840881037⟩ ⟨240469918478664, 240469918684515⟩ = true)

theorem expBase829 : Contains FixedConstants.scale ⟨260158476574363, 260158476685918⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (829 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240456305297319, 240456305503534⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (829 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log829 (by decide :
    checkBase ⟨1891573810806540, 1891573812495404⟩ ⟨260158476574363, 260158476685918⟩ ⟨240456305297319, 240456305503534⟩ = true)

theorem expBase830 : Contains FixedConstants.scale ⟨260154801202536, 260154801337969⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (830 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240449511283923, 240449511534274⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (830 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log830 (by decide :
    checkBase ⟨1891913140644523, 1891913144528895⟩ ⟨260154801202536, 260154801337969⟩ ⟨240449511283923, 240449511534274⟩ = true)

theorem expBase832 : Contains FixedConstants.scale ⟨260147463879075, 260147464064097⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (832 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240435948351754, 240435948693761⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (832 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log832 (by decide :
    checkBase ⟨1892590575458152, 1892590583902416⟩ ⟨260147463879075, 260147464064097⟩ ⟨240435948351754, 240435948693761⟩ = true)

theorem expBase833 : Contains FixedConstants.scale ⟨260143801943001, 260143802079345⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (833 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240429179461043, 240429179713067⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (833 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log833 (by decide :
    checkBase ⟨1892928685830726, 1892928689771398⟩ ⟨260143801943001, 260143802079345⟩ ⟨240429179461043, 240429179713067⟩ = true)

theorem expBase835 : Contains FixedConstants.scale ⟨260136491352544, 260136491476284⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (835 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240415666515091, 240415666743811⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (835 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log835 (by decide :
    checkBase ⟨1893603686689903, 1893603689448375⟩ ⟨260136491352544, 260136491476284⟩ ⟨240415666515091, 240415666743811⟩ = true)

theorem expBase836 : Contains FixedConstants.scale ⟨260132842682123, 260132842830960⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (836 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240408922429516, 240408922704621⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (836 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log836 (by decide :
    checkBase ⟨1893940579636606, 1893940584703174⟩ ⟨260132842682123, 260132842830960⟩ ⟨240408922429516, 240408922704621⟩ = true)

theorem expBase838 : Contains FixedConstants.scale ⟨260125558606997, 260125558731646⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (838 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240395459061212, 240395459291602⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (838 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log838 (by decide :
    checkBase ⟨1894613161658596, 1894613164473360⟩ ⟨260125558606997, 260125558731646⟩ ⟨240395459061212, 240395459291602⟩ = true)

theorem expBase839 : Contains FixedConstants.scale ⟨260121923162248, 260121923274804⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (839 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240388739703783, 240388739911819⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (839 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log839 (by decide :
    checkBase ⟨1894948850963434, 1894948852652298⟩ ⟨260121923162248, 260121923274804⟩ ⟨240388739703783, 240388739911819⟩ = true)

theorem expBase841 : Contains FixedConstants.scale ⟨260114665387616, 260114665512564⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (841 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240375325509885, 240375325740818⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (841 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log841 (by decide :
    checkBase ⟨1895619029233054, 1895619032047822⟩ ⟨260114665387616, 260114665512564⟩ ⟨240375325509885, 240375325740818⟩ = true)

theorem expBase842 : Contains FixedConstants.scale ⟨260111043048991, 260111043174038⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (842 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240368630656583, 240368630887696⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (842 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log842 (by decide :
    checkBase ⟨1895953521223358, 1895953524038122⟩ ⟨260111043048991, 260111043174038⟩ ⟨240368630656583, 240368630887696⟩ = true)

theorem expBase844 : Contains FixedConstants.scale ⟨260103811404872, 260103811542311⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (844 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240355265316840, 240355265570849⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (844 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log844 (by decide :
    checkBase ⟨1896621314512692, 1896621318453356⟩ ⟨260103811404872, 260103811542311⟩ ⟨240355265316840, 240355265570849⟩ = true)

theorem expBase845 : Contains FixedConstants.scale ⟨260100202084763, 260100202222301⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (845 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240348594802720, 240348595056908⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (845 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log845 (by decide :
    checkBase ⟨1896954618254066, 1896954622194738⟩ ⟨260100202084763, 260100202222301⟩ ⟨240348594802720, 240348595056908⟩ = true)

theorem expBase847 : Contains FixedConstants.scale ⟨260092996390259, 260092996528605⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (847 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240335277976780, 240335278232454⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (847 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log847 (by decide :
    checkBase ⟨1897620044038957, 1897620048035925⟩ ⟨260092996390259, 260092996528605⟩ ⟨240335277976780, 240335278232454⟩ = true)

theorem expBase848 : Contains FixedConstants.scale ⟨260089399984358, 260089400146578⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (848 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240328631606073, 240328631905864⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (848 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log848 (by decide :
    checkBase ⟨1897952166819804, 1897952173012268⟩ ⟨260089399984358, 260089400146578⟩ ⟨240328631606073, 240328631905864⟩ = true)

theorem expBase850 : Contains FixedConstants.scale ⟨260082220056523, 260082220206139⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (850 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240315362949877, 240315363226368⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (850 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log850 (by decide :
    checkBase ⟨1898615241868207, 1898615246878483⟩ ⟨260082220056523, 260082220206139⟩ ⟨240315362949877, 240315363226368⟩ = true)

theorem expBase851 : Contains FixedConstants.scale ⟨260078636508182, 260078636634124⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (851 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240308740614932, 240308740847670⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (851 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log851 (by decide :
    checkBase ⟨1898946195359744, 1898946198174514⟩ ⟨260078636508182, 260078636634124⟩ ⟨240308740614932, 240308740847670⟩ = true)

theorem expBase853 : Contains FixedConstants.scale ⟨260071482157298, 260071482271248⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (853 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240295519771982, 240295519982553⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (853 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log853 (by decide :
    checkBase ⟨1899606935605382, 1899606937294248⟩ ⟨260071482157298, 260071482271248⟩ ⟨240295519771982, 240295519982553⟩ = true)

theorem expBase854 : Contains FixedConstants.scale ⟨260067911328244, 260067911466675⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (854 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240288921214341, 240288921470148⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (854 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log854 (by decide :
    checkBase ⟨1899936723593608, 1899936727534276⟩ ⟨260067911328244, 260067911466675⟩ ⟨240288921214341, 240288921470148⟩ = true)

theorem expBase856 : Contains FixedConstants.scale ⟨260060782361823, 260060782512643⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (856 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240275747823103, 240275748101796⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (856 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log856 (by decide :
    checkBase ⟨1900595144329044, 1900595149395608⟩ ⟨260060782361823, 260060782512643⟩ ⟨240275747823103, 240275748101796⟩ = true)

theorem expBase857 : Contains FixedConstants.scale ⟨260057224216797, 260057224331144⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (857 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240269172974711, 240269173186004⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (857 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log857 (by decide :
    checkBase ⟨1900923780003514, 1900923781692380⟩ ⟨260057224216797, 260057224331144⟩ ⟨240269172974711, 240269173186004⟩ = true)

theorem expBase859 : Contains FixedConstants.scale ⟨260050120474517, 260050120589064⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (859 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240256046733161, 240256046944818⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (859 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log859 (by decide :
    checkBase ⟨1901579899127436, 1901579900816300⟩ ⟨260050120474517, 260050120589064⟩ ⟨240256046733161, 240256046944818⟩ = true)

theorem expBase860 : Contains FixedConstants.scale ⟨260046574857314, 260046575008528⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (860 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240249495302509, 240249495581914⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (860 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log860 (by decide :
    checkBase ⟨1901907384388126, 1901907389454694⟩ ⟨260046574857314, 260046575008528⟩ ⟨240249495302509, 240249495581914⟩ = true)

theorem expBase862 : Contains FixedConstants.scale ⟨260039496168820, 260039496295853⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (862 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240236415890158, 240236416124877⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (862 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log862 (by decide :
    checkBase ⟨1902561218477834, 1902561221292598⟩ ⟨260039496168820, 260039496295853⟩ ⟨240236415890158, 240236416124877⟩ = true)

theorem expBase863 : Contains FixedConstants.scale ⟨260035963053093, 260035963168036⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (863 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240229887825725, 240229888038102⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (863 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log863 (by decide :
    checkBase ⟨1902887566876428, 1902887568565292⟩ ⟨260035963053093, 260035963168036⟩ ⟨240229887825725, 240229888038102⟩ = true)

theorem expBase865 : Contains FixedConstants.scale ⟨260028909212117, 260028909339448⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (865 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240216854855800, 240216855091060⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (865 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log865 (by decide :
    checkBase ⟨1903539129074310, 1903539131889080⟩ ⟨260028909212117, 260028909339448⟩ ⟨240216854855800, 240216855091060⟩ = true)

theorem expBase866 : Contains FixedConstants.scale ⟨260025388480341, 260025388607770⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (866 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240210349937627, 240210350173065⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (866 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log866 (by decide :
    checkBase ⟨1903864345697562, 1903864348512326⟩ ⟨260025388480341, 260025388607770⟩ ⟨240210349937627, 240210350173065⟩ = true)

theorem expBase868 : Contains FixedConstants.scale ⟨260018359326810, 260018359478814⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (868 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240197363108784, 240197363389619⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (868 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log868 (by decide :
    checkBase ⟨1904513652764344, 1904513657830912⟩ ⟨260018359326810, 260018359478814⟩ ⟨240197363108784, 240197363389619⟩ = true)

theorem expBase869 : Contains FixedConstants.scale ⟨260014850910512, 260014851038238⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (869 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240190881207580, 240190881443557⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (869 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log869 (by decide :
    checkBase ⟨1904837747176922, 1904837749991690⟩ ⟨260014850910512, 260014851038238⟩ ⟨240190881207580, 240190881443557⟩ = true)

theorem expBase871 : Contains FixedConstants.scale ⟨260007846291302, 260007846419226⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (871 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240177940231381, 240177940467717⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (871 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log871 (by decide :
    checkBase ⟨1905484816360434, 1905484819175202⟩ ⟨260007846291302, 260007846419226⟩ ⟨240177940231381, 240177940467717⟩ = true)

theorem expBase872 : Contains FixedConstants.scale ⟨260004350069265, 260004350221663⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (872 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240171481120444, 240171481401992⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (872 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log872 (by decide :
    checkBase ⟨1905807792868030, 1905807797934594⟩ ⟨260004350069265, 260004350221663⟩ ⟨240171481120444, 240171481401992⟩ = true)

theorem expBase874 : Contains FixedConstants.scale ⟨259997369808443, 259997369948850⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (874 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240158585666379, 240158585925767⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (874 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log874 (by decide :
    checkBase ⟨1906452639023160, 1906452642963828⟩ ⟨259997369808443, 259997369948850⟩ ⟨240158585666379, 240158585925767⟩ = true)

theorem expBase875 : Contains FixedConstants.scale ⟨259993885726997, 259993885879080⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (875 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240152149243836, 240152149524790⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (875 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log875 (by decide :
    checkBase ⟨1906774508134487, 1906774513144767⟩ ⟨259993885726997, 259993885879080⟩ ⟨240152149243836, 240152149524790⟩ = true)

theorem expBase877 : Contains FixedConstants.scale ⟨259986929662787, 259986929779115⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (877 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240139299007619, 240139299222515⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (877 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log877 (by decide :
    checkBase ⟨1907417147006900, 1907417148695764⟩ ⟨259986929662787, 259986929779115⟩ ⟨240139299007619, 240139299222515⟩ = true)

theorem expBase878 : Contains FixedConstants.scale ⟨259983457631731, 259983457760346⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (878 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240132885104138, 240132885341729⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (878 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log878 (by decide :
    checkBase ⟨1907737915682896, 1907737918497660⟩ ⟨259983457631731, 259983457760346⟩ ⟨240132885104138, 240132885341729⟩ = true)

theorem expBase880 : Contains FixedConstants.scale ⟨259976525543669, 259976525721225⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (880 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240120079673140, 240120080001130⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (880 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log880 (by decide :
    checkBase ⟨1908378357353838, 1908378364672206⟩ ⟨259976525543669, 259976525721225⟩ ⟨240120079673140, 240120080001130⟩ = true)

theorem expBase881 : Contains FixedConstants.scale ⟨259973065517438, 259973065634161⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (881 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240113688201880, 240113688417494⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (881 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log881 (by decide :
    checkBase ⟨1908698036483344, 1908698038172208⟩ ⟨259973065517438, 259973065634161⟩ ⟨240113688201880, 240113688417494⟩ = true)

theorem expBase883 : Contains FixedConstants.scale ⟨259966157308195, 259966157425115⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (883 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240100927391001, 240100927606974⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (883 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log883 (by decide :
    checkBase ⟨1909336302010148, 1909336303699012⟩ ⟨259966157308195, 259966157425115⟩ ⟨240100927391001, 240100927606974⟩ = true)

theorem expBase884 : Contains FixedConstants.scale ⟨259962709119441, 259962709273018⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (884 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240094558040194, 240094558323875⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (884 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log884 (by decide :
    checkBase ⟨1909654891160872, 1909654896227440⟩ ⟨259962709119441, 259962709273018⟩ ⟨240094558040194, 240094558323875⟩ = true)

theorem expBase886 : Contains FixedConstants.scale ⟨259955824614017, 259955824743419⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (886 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240081841520924, 240081841759943⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (886 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log886 (by decide :
    checkBase ⟨1910290994199772, 1910290997014536⟩ ⟨259955824614017, 259955824743419⟩ ⟨240081841520924, 240081841759943⟩ = true)

theorem expBase887 : Contains FixedConstants.scale ⟨259952388255085, 259952388372399⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (887 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240075494273819, 240075494490507⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (887 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log887 (by decide :
    checkBase ⟨1910608507460476, 1910608509149340⟩ ⟨259952388255085, 259952388372399⟩ ⟨240075494273819, 240075494490507⟩ = true)

theorem expBase889 : Contains FixedConstants.scale ⟨259945527262001, 259945527391698⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (889 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240062821687273, 240062821926828⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (889 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log889 (by decide :
    checkBase ⟨1911242459815756, 1911242462630524⟩ ⟨259945527262001, 259945527391698⟩ ⟨240062821687273, 240062821926828⟩ = true)

theorem expBase890 : Contains FixedConstants.scale ⟨259942102616136, 259942102758116⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (890 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240056496325627, 240056496587865⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (890 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log890 (by decide :
    checkBase ⟨1911558901090278, 1911558905030946⟩ ⟨259942102616136, 259942102758116⟩ ⟨240056496325627, 240056496587865⟩ = true)

theorem expBase892 : Contains FixedConstants.scale ⟨259935265000483, 259935265142658⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (892 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240043867417481, 240043867680072⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (892 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log892 (by decide :
    checkBase ⟨1912190719476032, 1912190723416696⟩ ⟨259935265000483, 259935265142658⟩ ⟨240043867417481, 240043867680072⟩ = true)

theorem expBase893 : Contains FixedConstants.scale ⟨259931852012954, 259931852143044⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (893 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240037563837646, 240037564077914⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (893 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log893 (by decide :
    checkBase ⟨1912506098198266, 1912506101013036⟩ ⟨259931852012954, 259931852143044⟩ ⟨240037563837646, 240037564077914⟩ = true)

theorem expBase895 : Contains FixedConstants.scale ⟨259925037610602, 259925037740887⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (895 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240024978299661, 240024978540282⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (895 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log895 (by decide :
    checkBase ⟨1913135796401680, 1913135799216448⟩ ⟨259925037610602, 259925037740887⟩ ⟨240024978299661, 240024978540282⟩ = true)

theorem expBase896 : Contains FixedConstants.scale ⟨259921636148102, 259921636351589⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (896 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240018696252897, 240018696628709⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (896 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log896 (by decide :
    checkBase ⟨1913450114631238, 1913450124201402⟩ ⟨259921636148102, 259921636351589⟩ ⟨240018696252897, 240018696628709⟩ = true)

theorem expBase898 : Contains FixedConstants.scale ⟨259914844839657, 259914844970236⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (898 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨240006153859521, 240006154100676⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (898 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log898 (by decide :
    checkBase ⟨1914077710190256, 1914077713005020⟩ ⟨259914844839657, 259914844970236⟩ ⟨240006153859521, 240006154100676⟩ = true)

theorem expBase899 : Contains FixedConstants.scale ⟨259911454903510, 259911455034188⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (899 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239999893345765, 239999893587100⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (899 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log899 (by decide :
    checkBase ⟨1914390982316868, 1914390985131636⟩ ⟨259911454903510, 259911455034188⟩ ⟨239999893345765, 239999893587100⟩ = true)

end F8Direct.FixedExpBase
