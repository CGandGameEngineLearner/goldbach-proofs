import Mathlib
import Conjectures.TriangleLogSaving.Ol05.Base

/- BadFive -/

namespace F
def badTape : ℕ := 0x85a767a085a7676d85a75e6785a74b6785a7246785a71667709530427079051a69861c5769861c3869860a1c6986071c658421746584214d6584213a65842137658410215e893c6d5b9e48785b9e48555b9e18485b9e16485b9e13485b9e05485b9e024859724e834a8e5f604a8e435f4a8e325f4a8e2d5f4a8e29604a8e29434a8e29324a8e292d49a36e9c49a36e9a49a36e9349a36e9049a36e8f49a36e8949a36e8449a36e8349a36e8049a36e7249a36b6e49a3666e49a3656e49a3626e49a35e6e49a3596e49a3436e49a31b6e49a3096e497267a3489e595b48722579438421604384214a438421324384212d41a53c7841a53c5541a51f3c41a51d3c41a5143c41a5133c3c895e643c89455e3c892f5e3c89255e3c89215e3c890f5e3c890d5e34704d75347026753070429530702f95298e444a298e364a298e264a298e154a25721b482184646521844565218443642184434521843c4321843c6521840f4321840f6521653c84216537841c864c691c8636691c860d691c8606691b72253a1b72253b1a7007791a7005790b3a10460b3a02100b3904190b3904220b22393f0b22173f097217380972173d08814c6708811e4c0881104ca582a5a7a582a5a4a582a5a3a582a597a582a58aa582a585a578a582a572a5a7a572a5a4a572a5a3a572a597a572a58aa572a585a572a578a56ea582a56ea572a56ca5a7a56ca5a4a56ca5a3a56ca597a56ca58aa56ca585a56ca578a56ca56ea564a5a7a564a5a4a564a5a3a564a597a564a58aa564a585a564a578a564a56ea555a582a555a572a555a56ca555a564a554a5a7a554a5a4a554a5a3a554a597a554a58aa554a585a554a578a554a56ea554a555a553a5a7a553a5a4a553a5a3a553a597a553a58aa553a585a553a578a553a56ea553a555a54ea5a7a54ea5a4a54ea5a3a54ea597a54ea58aa547a5a7a547a5a4a547a5a3a547a597a547a58aa547a585a547a578a547a56ea547a555a545a5a7a545a5a4a545a5a3a545a597a545a58aa545a585a545a578a545a56ea545a555a542a5a7a542a5a4a542a5a3a542a597a542a58aa542a585a542a578a542a56ea542a555a541a5a7a541a5a4a541a5a3a541a597a541a58aa541a585a541a582a541a56ea541a56ca541a564a541a554a541a553a541a54ea541a547a541a545a541a542a53ca5a7a53ca5a4a53ca5a3a53ca597a53ca58aa53ca585a53ca578a53ca56ea53ca555a539a5a7a539a5a3a539a597a539a58aa539a585a539a578a539a56ea539a555a539a541a537a5a7a537a5a4a537a5a3a537a597a537a58aa537a585a537a578a537a56ea537a555a535a5a7a535a5a4a535a5a3a535a597a535a58aa535a585a535a578a535a56ea535a555a535a541a533a5a7a533a5a4a533a5a3a533a597a533a58aa533a585a533a578a533a56ea533a555a533a541a530a5a7a530a5a4a530a5a3a530a597a530a58aa530a585a530a578a530a56ea530a555a52fa5a7a52fa5a4a52fa5a3a52fa597a52fa58aa52fa585a52fa578a52fa56ea52fa555a52fa541a52da5a7a52da5a4a52da5a3a52da597a52da58aa52da585a52da578a52da56ea52da555a52da541a52ca5a7a52ca5a3a52ca597a52ca58aa52ca585a52ca578a52ca56ea52ca555a52ca541a525a5a7a525a5a4a525a5a3a525a597a525a58aa525a585a525a578a525a56ea525a555a525a541a524a5a7a524a5a4a524a5a3a524a597a524a58aa524a541a522a5a7a522a5a4a522a5a3a522a597a522a58aa522a541a521a5a7a521a5a4a521a5a3a521a597a521a58aa521a541a519a5a7a519a5a4a519a5a3a519a597a519a58aa519a585a519a578a519a56ea519a555a519a541a517a5a7a517a5a3a517a597a517a58aa517a585a517a578a517a56ea517a555a517a541a50fa5a7a50fa5a3a50fa597a50fa58aa50fa585a50fa578a50fa56ea50fa555a50fa541a50da5a7a50da5a4a50da5a3a50da597a50da58aa50da585a50da578a50da56ea50da555a50da541a50aa5a7a50aa5a4a50aa5a3a50aa597a50aa58aa05ca0779f569f809e9b9ea09e859e9b9e7d9e9b9e7b9e9b9e7a9ea09e7a9e859e7a9e7d9e7a9e7b9e799ea09e799e859e799e7d9e799e7b9e789e9b9e789e7a9e789e799e6e9e9b9e6e9e7a9e6e9e799e6d9e9b9e6d9e7a9e6d9e799e659e9b9e659e7a9e659e799e639e9b9e639e7a9e639e799e619e9b9e619e7a9e619e799e5e9e9b9e5e9e7a9e5e9e799e5b9ea09e5b9e9b9e5b9e979e5b9e959e5b9e8c9e5b9e889e5b9e859e5b9e7d9e5b9e7c9e5b9e7b9e5b9e7a9e5b9e799e5b9e759e5b9e749e5b9e6e9e5b9e6d9e5b9e689e5b9e659e5b9e639e5b9e619e5b9e5e9e5a9e5b9e599e9b9e599e7a9e599e799e599e5b9e559e9b9e559e7a9e559e799e4e9e9b9e4e9e7a9e4e9e799e4e9e5b9e4c9e9b9e4c9e7a9e4c9e799e4c9e5b9e4b9e9b9e4b9e7a9e4b9e799e4b9e5b9e439e9b9e439e7a9e439e799e439e5b9e3f9e9b9e3f9e7a9e3f9e799e3f9e5b9e249e9b9e249e7a9e249e799e249e5b9e239e9b9e239e7a9e239e799e239e5b9e229e9b9e229e7a9e229e799e229e5b9e219e9b9e219e7a9e219e799e219e5b9e169e9b9e169e7a9e169e799e159e9b9e159e7a9e159e799e159e5b9e139e9b9e139e7a9e139e799e0a9e9b9e0a9e7a9e0a9e799e0a9e5b9e039e9b9e039e7a9e039e799e039e5b9b479b689a6c9aa39a6c9a9c9a6c9a939a6c9a909a6c9a8f9a6c9a899a6c9a849a6c9a839a659a6c9a5e9a6c9a599a6c9a439a6c9850986f957495a69574959c9574959995749591957495909574958d957495849574958395739574956a9574955d9574954e957495449574954295749524957495219574946494aa946494a4946494a29464949d946494999464948e946494819464947d946494769464946d9463946494619464944c9464944a94648e4a8ea18e4a8e9d8e4a8e968e4a8e938e4a8e928e4a8e8c8e4a8e828e4a8e7b8e4a8e4b8e3f8e4a8e298eaa8e298ea28e298e9d8e298e998e298e968e298e948e298e818e298e7d8e298e6d8e298e638e298e618e298e4c8e298e4a8c5a8ca18c5a8c9d8c5a8c968c5a8c938c5a8c928c5a8c8e8c5a8c828c5a8c7b8c5a8c5f8c4f8c5a8c4b8c5a8c3f8c5a8c298c5a898889938988898f897189938971898f896d8993896d898f896389938963898f896189938961898f895c8993895c898f895189938951898f895089938950898f894c8993894c898f893c89a3893c899c893c899a893c8993893c8990893c898f893c8988893c8984893c8983893c8971893c896d893c896b893c8966893c8963893c8962893c8961893c895c893c8951893c8950893c894c893c8943893689938936898f8936893c892f8993892f898f892e8993892e898f892e893c892b8993892b898f892b893c892789938927898f8927893c892589938925898f892089938920898f8920893c891c8993891c898f891c893c891b8993891b898f891b893c891889938918898f8918893c891489938914898f8914893c891189938911898f8911893c890d8993890d898f890889938908898f8908893c890689938906898f8906893c88588889885888718858886d88588863885888618858885c8851885888508858884c885888368858882e8858882b88588827885888208858881c8858881b8858881888588814885888118858880d8858880888588753878d875387858753877e8753876e875387678753875f8751875387498753873f87538732875387238753871e87538711875387108753870e8753870b875387088753870687538704875387008753866986a9866986a6866986a0866986988669868b865c866986508669861c86a7861c86a1861c86a0861c869f861c8698861c8680861c8677861c866f861c8669856e85a7856d85a7856d856e855e85a7855e856e854b85a7854b856e853f85a7852485a78524856e852385a7851685a78516856e844384a68443849c844384998443849584438491844384908443848d84438483844384738443846a8443845d8443844484428443842184a38421849c8421849a84218493842184908421848f84218489842184838421846b8421846684218462842184438040809f802c809f8028809f8003809f7f547f8a7f547f7b7f547f737f547f6a7f547f607f547f5d7f527f547f4f7f547f4d7f547f4b7f547f447f547f3d7f547f387f547f367f547f347f547f2e7f547f2b7f547f2a7f547f297f547f277f547f267f547f207f547f157f547f0c7f547f097f547f037f547f017f547e6e7ea97e677ea97e0e7ea97e067ea97c407ca97c407c7e7c407c7d7c407c767c407c607c407c527c407c4a7c407c437c397c407c337c407c317c407c2d7c407c177c407c167c407c157c407c137c407c0f7c407c0c7c407c097c407c047c407c007c40777077a0773077a0772677a0770577a0754575a8752375a8751275a874657495744d7495743a74957437749574107495726772a572677282726772807267726c72647267725972a572597282725972807259726c7259726472547267725472597253726772537259724e726772497259724872a5724872827248728072487254724872537248724e724872497247726772477259724772487245726772457259724572487242726772427259723d72a5723d7282723d7280723d726c723d7264723d7254723d7253723d724e723d7249723d7247723d7245723d7242723c7280723c7267723c7259723c7249723c7248723b72a5723b7282723b7280723b726c723b7264723b7254723b7253723b724e723b7249723b7247723b7245723b7242723b723c7239726772397259723972487239723d7239723b72377280723772677237725972377249723772487237723d7237723b7235726772357259723572487235723d7235723b7233726772337259723372487233723b72307280723072677230725972307249723072487230723d7230723b722f7267722f7259722f723d722f723b722d7267722d7259722d7248722d723b722c7267722c7259722c7248722c723d722c723b72257267722572597225723d7225723b72247267722472487224723d7224723b72227267722272487222723d7222723b72217267722172487221723d7221723b721b7267721b7259721b7248721b723d721b723c721b7237721b72307219726772197259721972487219723d7219723b7217726772177259721772487217723d7217723b720f7267720f7259720f7248720f723d720f723b720d7267720d7259720d7248720d723d720d723b720a7280720a7267720a7249720a7248720a723d720a723b720a721b7209726772097259720972487209723c7209723b72097237720972307209720a707770a870627077706270747058707770587062705770777057706270487077704870627042707770427074704270587042705770427048704070777034707770347074703470587034705770347048703070a8703070627030705870307057703070487030704070307034702670a8702670627026705870267057702670487026704270267040701a7077701a7074701a7058701a7057701a7048701a7030701a702670067077700670747006705870067057700670487006703070067026700570a870057062700570587005705770057048700570427005704070057034700570066f226f986f0b6f986f026f986846689b6819689b680e689b6574657d65746578655e657d655e6578655e65746559657d6559657865596574654d657d654d6578654d655e654d6559654365746543654d653a657d653a655e653a6559653a65436537657d653765786537655e6537655965376543652165746521655e652165596521654d6521653a6510657d651065786510655e651065596510654365106521650365746503655e650365596503653a65036537650365105c2f5ca05c2e5ca05c085ca05a355a8c5a1d5a8c5a015a8c5678569f563e569f563b569f5612569f5435547f542d547f5425547f5424547f534253875339538753195387530a538750635098502050985014509850115098498d49a3498749a3498049a3497e49a3497249a3496749a3495f49a3495149a3493f49a3493249a3492349a3491e49a3491b49a3491149a3491049a3490e49a3490b49a3490949a3490849a3490649a3490449a3490049a34730479b472f479b4722479b4717479b45644575453c45754534453c452345644523453c4521457545214534451245644512453c45124521450f4575450f4534450f4523411f415e411f4158411f413c411f412a411e411f411d415e411d413c411d412a411d411e4114415e411441584114413c4114412a411341584113413c4113412a4113411e3b723b783b673b783b563b723b563b673b563b593b483b783b483b563b3e3b723b3e3b673b3e3b593b3d3b783b3d3b563b3d3b3e3b123b723b123b673b123b593b123b483b123b3d376c37743765376c374e3774374d376c374d374e373a376c373a374e37333774373337653733373a372c3774372c3765372c374d3710374e371037333710372c370d3774370d3765370d374d370d373a370d37103554355a352d355a3525355a3524355a351d3554351d352d351d3524350135543501352d3501352535013524326c327e3260326c3257327e32573260324a326c324a32573244327e3244324a3243326c3243325732433244322d3257322d3244321d327e321d3260321d324a321d3243321d322d321032603210324a321032433210322d320632603206324a320632433206322d3204326c32043257320432443204321d3200326c32003257320032443200321d3047307730473070302f3077302630473026302f302230773022307030223026301730773017307030173026300530473005302f300530222a5d2a5e2a582a7b2a522a5e2a522a582a412a7b2a412a5d2a412a522a3c2a7b2a3c2a5d2a3c2a522a202a5e2a202a582a202a412a202a3c2a1e2a7b2a1e2a5d2a1e2a522a1e2a202a012a5e2a012a582a012a412a012a3c281a2880281a282c28162880281628402816282c28072880280728402807282c2803281a280328071f411f8a1f1d1f8a1f141f8a1f131f8a1b511b551b461b611b461b511b3a1b611b3a1b511b311b611b311b511b2b1b551b2b1b461b2b1b311b251b551b251b3a1b251b311953196819461953194219681939196819391946190e1953190e1942190a1968190a1946190a190e185b1871185b186d1827185b1805186d18051827180218711802186d180218270d4c0d6c0d370d4c0d360d6c0d360d4e0d360d370d330d4c0d330d360d2c0d4c0d2c0d360d1c0d6c0d1c0d4e0d1c0d370d1c0d330d060d4e0d060d370d060d330d060d2c0c4d0c760c4d0c6b0c4b0c760c4b0c6b0c340c760c330c4b0c330c340c2e0c6b0c2e0c330c130c4d0c130c340c130c2e0b6f0b710b5f0b6f0b3a0b6f0b390b6f0b290b6f0b230b710b230b3a0b230b390b230b290b220b710b220b5f0b220b3a0b220b290b1e0b6f0b1e0b220b0e0b710b0e0b6f0b0e0b3a0b0e0b390b0e0b290b0e0b220b020b710b020b5f0b020b390b020b290b020b1e0b020b0e094f096609380966092709660917096a09170938091709270916096a0916094f0916093809160927085c0881085108810851085c082f0881082f0851082e0881082e0851081108810811085c0811082f0811082e08060881072807690728075707280738071a0769071a0738071607690716075707160738070a0728070a071a045f047d0452045f0451047d0439045104230452042304390410047d0410045204100439025b026f0222025b0218026f02180222020b025b020b02180205026f02050222003f00620031003f001e0062001e00310015001e001100620011003100110015000f003f000f0011
def bad (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let v := badTape >>> (32*k)
  ((v >>> 24) % 256, (v >>> 16) % 256, (v >>> 8) % 256, v % 256)
end F

/- NeedFive -/

namespace F
open Finset
namespace Petal
def three : ℕ := 0x31300e1f1e0533320e1b1a040521200d2d002f2e0d0727265b5a0a1d1c041265641947466712083f3e17184342194948072928062322146d6c2b2a08146f6e39381006252435340f5554035756031741405d5c0aaf71704d4c010f36373b3a1151500207610c0c63624e4f01af3c3d9f1a01af73721369684b4a005859098eac465253021e7cab3e9e955f5e0b1c9c80184544136b6a9e2a84ad88649230a13290ab388aaaa98120ac89003a9aa48808a78f6caa7c9c269f9a6e7728a592a8427da6223c87a3ae8d487c1b8994a9409e8a0776a9249d982e3493a79c5a991d91817b4aa09f5c8b4ca88096aa65a8678336ad8c9d89688ba96287a544ad47849b50827552aa784ead9531801f7b9998ad6d7d54a19d77567f8a219b58977f3f9f9170a027ac01a8896a74ab49338d827690297ea5419b729178a7432d8b855e8ea69b796fa64584892381768b618984638aa4827895a47d4d87778a257e9755754f8c7f90a777359291a501932b823974889674a67f962f577591778ea199a281ab8b807e71a4378e867d5b9a7e5d889975a89f75699d7b909b748f9e76733b988051aa85798ba28ca5853d97a099ac826ba78678538d9aab839474a29f94867e9d939885a39c92859084a298794b7b8aa67693a37c8da39777ae7f92ad8fa4019c78877d94ac599601ae87867c97a78883a07b95ae9e8e815f8f838ca0807993aa
def six : ℕ := 0x3231190f0700201f190c06003433150f09001c1b180e050022211a11060000002e0e0100302f140e070028270f0e08005c5b190b07001e1d1910050066651306050048471a0f0500006813120900403f181007004443191108004a491a120900002a2912080024231a1107006e6d150605002c2b180e0900706f15100700003a3911090000262512070036351a10080056551910040058571a1104004241181108005e5d1a0b08000072711007004e4d1a1102000038371009003c3b1812060052510f0e030000621a0d08000064630d090000504f120200003e3d060500a01b130e02000074731108006a69141108004c4b191001005a59190a0700ad8f470b0500005453120300ac7d1f0c029f963f130c070000605f0c099d811d131003004645191209006c6b1412099f852b130e0400ae89650a05a29331140c0700ac91330b0900ab8b390a09aa82211511030000ad8a0a01a59b3b140d0600a889150a0900ab906d0b059d7d27130e02a09b6f130d07a67829151201a99343150c08a77e23151103a4883d140a0500af8e490b098a7d1c180a02aa9541150c08009f8b130a08aa77251512019e992f130d07a89435150c089d9a5b130d0792821e190c03a17c4b141002a08c5d130a08a9814d15110300ab97660d06a9846815120400ae8d370b099e8a69130a08aa8c63150a09a68845150a0900ae85480f049c8351130e0400ab7653120100ae794f1201968132190c039a7c20190d0200ae996e0d06a27e551410039e78571311018b80221a0a039c9859130d07a08040131003a19271140c070000ad280f02a98a6b150a0900ac754a12018e8334150b040091772a0b01a67f421511039c9273130c08a87944151101008c862e0a04a78f5f150b099c7a70131002a785461512048a82241a0a038c77621a0a01008a85640a04a58b83140a04a59679140c01887e4e1a0a03008b78260a01987f56190d03008d76500b01a89180150b039378361a0c0100a692150c0294832c180c040089753a0a01a79775150d01978030140d039276581a0c01a28f78140b01a39a82140d0300ac8c810a03a57f72141003008f87380b049b7e5c190d03897f5e1a0a03a99a76150d01a0766a1311019e917c130b029c9075130b019f777413110199813c180d0300ab86520f04a38c7a140a02a68d86150b04a1983e140d0600ad9a830d04a8876c151204008e79540b0100ac9b840d04a39575140c01a09587130c049e947f130c03a49986140d049d9386130c04a39185140b04997a4c190d02a78b7c150a02a49477140c01a48e7d140b0200af98780d0100ae93800c0300a590140b029d8879130a0100ad957e0c0300975a190d0200af88870a04a8987d150d02a18984140a0400af967c0c029f8f82130b03009084600b04a18d81140b0300ab947a0c02
def colDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w =>
    let i := w % 256
    if i = 0 then 0 else (1 <<< (i-1)) ||| colDigits n (w >>> 8)
def col (x : ℕ) := colDigits 6 (six >>> (48*x)) % (2^175)
def transposed := (List.range 171).all fun x => (List.range 175).all fun i =>
  (col x).testBit i == (decide (i ∉ L) && (code i).testBit x)
def many (n : ℕ) := (n &&& (n-1)) != 0
def triKey (x y z : ℕ) := (x, min y z, x, max y z)
def quadKey (x y z w : ℕ) := (min x y, max x y, min z w, max z w)
def findK (v : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | m+1, i =>
    let j := i + 2^m
    findK v m (if j < 1321 ∧ ((badTape >>> (32*j)) % (2^32)) ≤ v then j else i)
def addr (t : ℕ × ℕ × ℕ × ℕ) :=
  let (x,y,z,w) := t
  if x = z then findK (((x*256+y)*256+z)*256+w) 11 0
  else 1321 + (List.range 111).findIdx (fun j => bad (1321+j) == t)
def found (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let j := addr t
  decide (j < 1432) && bad j == t
def tBits (x y z : ℕ) := (col x ^^^ col y) &&& (col x ^^^ col z)
def qBits (x y z w : ℕ) :=
  let p := col x ^^^ col y
  p ^^^ (p &&& (col z ^^^ col w))
def seen (t : ℕ × ℕ × ℕ × ℕ) :=
  let (x,y,z,w) := t
  if x = z then tBits x y w else qBits x y z w
abbrev proper (x y z w : ℕ) :=
  x < y ∧ z < w ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w
def rightShape (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x,y,z,w) := t
  decide (x < 171 ∧ y < 171 ∧ z < 171 ∧ w < 171 ∧
    ((x = z ∧ x ≠ y ∧ x ≠ w ∧ y < w) ∨ proper x y z w))
def verify (i : ℕ) : Bool :=
  let t := bad i
  let n := seen t
  addr t == i && rightShape t && n != 0 && !many n && ((t.1 == t.2.2.1) == decide (i < 1321))
def trio (x y z : ℕ) := many (tBits x y z) || found (triKey x y z)
def exceptionQ (t : ℕ × ℕ × ℕ × ℕ) :=
  let (x,y,z,w) := t
  decide (¬ proper x y z w) || found t
def quad (x y z w : ℕ) := many (qBits x y z w) || exceptionQ (quadKey x y z w)

def pick (x k : ℕ) := (three >>> (24*x + 8*k)) % 256
def petal (x i : ℕ) := (List.range 171).filter fun y =>
  y != x && (i == 175 || (code i).testBit y)
def twoOK (x i j : ℕ) :=
  (petal x i).all fun y => (petal x j).all fun z => trio x y z
def allOK (x i j k : ℕ) :=
  (petal x i).all fun y => (petal x j).all fun z => (petal x k).all fun w =>
    quad x y z w && quad x z y w && quad x w y z
def OK (x i j k : ℕ) := decide (
  i < 175 ∧ j < 175 ∧ i ∉ L ∧ j ∉ L ∧ i ≠ j ∧
  (code i &&& code j) = 2^x ∧
  (k = 175 ∨ (k < 175 ∧ k ∉ L ∧ i ≠ k ∧ j ≠ k ∧
    (code i &&& code k) = 2^x ∧ (code j &&& code k) = 2^x)) ∧
  twoOK x i j ∧ twoOK x i k ∧ twoOK x j k ∧ allOK x i j k)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem verify_ok : (List.range 1432).all verify = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem transpose_ok : transposed = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem cover_ok : (List.range 171).all
    (fun x => OK x (pick x 0) (pick x 1) (pick x 2)) = true := by decide +kernel

end Petal
end F

namespace F
open Finset
namespace Petal
section
variable {i x y : ℕ}
theorem inCol (hx : x ∈ D) (hi : i ∈ I) : (col x).testBit i ↔ i ∉ L ∧ x ∈ r i := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp transpose_ok x
    (List.mem_range.mpr (mem_range.mp hx))) i (List.mem_range.mpr (mem_range.mp hi))
  rw [r,mem_filter,and_iff_right hx,beq_iff_eq.mp e,Bool.and_eq_true,decide_eq_true_eq]

theorem active (hx : x ∈ D) (hy : y ∈ D) (h : (col x ^^^ col y).testBit i) :
    i ∈ I ∧ i ∉ L := by
  have hi : i ∈ I := by
    by_contra hi
    have g : ¬ i < 175 := mt mem_range.mpr hi
    simp only [col,Nat.testBit_xor,Nat.testBit_mod_two_pow,decide_eq_false g] at h
    simp at h
  refine ⟨hi,fun g => ?_⟩
  have a := Bool.eq_false_iff.mpr (fun q => (inCol hx hi).mp q |>.1 <| g)
  have b := Bool.eq_false_iff.mpr (fun q => (inCol hy hi).mp q |>.1 <| g)
  simp [Nat.testBit_xor,a,b] at h

theorem less (p q : ℕ) : (p ^^^ (p &&& q)).testBit i ↔ p.testBit i ∧ ¬ q.testBit i := by
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit i <;> cases q.testBit i <;> decide

end
section
variable {i j x y z w n : ℕ}
theorem diff (hx : x ∈ D) (hy : y ∈ D) (hi : i ∈ I) (hl : i ∉ L) :
    (col x ^^^ col y).testBit i ↔ sep (r i) x y := by
  rw [Nat.testBit_xor,sep,← (inCol hx hi).trans (and_iff_right hl),
    ← (inCol hy hi).trans (and_iff_right hl)]
  cases (col x).testBit i <;> cases (col y).testBit i <;> decide

theorem triBit (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hi : i ∈ I) (hl : i ∉ L) :
    (tBits x y z).testBit i ↔ sep (r i) x y ∧ sep (r i) x z := by
  rw [tBits,Nat.testBit_and,Bool.and_eq_true,diff hx hy hi hl,diff hx hz hi hl]

theorem quadBit (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (hi : i ∈ I) (hl : i ∉ L) :
    (qBits x y z w).testBit i ↔ sep (r i) x y ∧ ¬ sep (r i) z w := by
  simp only [qBits,less,diff hx hy hi hl,diff hz hw hi hl]

theorem powBit (hn : n ≠ 0) (h : many n = false) : ∃ k, n = 2^k :=
  (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp (by simpa [many] using h)

theorem manyTwo (d : i ≠ j) (hi : n.testBit i = true) (hj : n.testBit j = true) :
    many n = true := by
  by_contra! h
  obtain ⟨k,rfl⟩ := powBit (n := n) (by rintro rfl; simp at hi) (by simpa using h)
  simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hi hj
  exact d (hi.symm.trans hj)

theorem swap_trio (h : trio x y z) : trio x z y := by
  simpa only [trio,tBits,triKey,Nat.and_comm (col x ^^^ col y) (col x ^^^ col z),
    min_comm y z,max_comm y z] using h
theorem swap_last (h : quad x y w z) : quad x y z w := by
  simpa only [quad,qBits,quadKey,Nat.xor_comm (col w) (col z),
    min_comm w z,max_comm w z] using h
theorem swap_first (h : quad y x z w) : quad x y z w := by
  simpa only [quad,qBits,quadKey,Nat.xor_comm (col y) (col x),
    min_comm y x,max_comm y x] using h
end

section
variable {i j k x y z w : ℕ}
theorem base (hx : x ∈ D) : ∃ i j k, OK x i j k :=
  ⟨_,_,_,List.all_eq_true.mp cover_ok x (List.mem_range.mpr (mem_range.mp hx))⟩

theorem crosses (hx : x ∈ D) (e : (code i &&& code j) = 2^x) :
    x ∈ r i ∧ x ∈ r j ∧ ∀ y, y ≠ x → ¬ (y ∈ r i ∧ y ∈ r j) := by
  have h : (r i ∩ r j : Finset ℕ) = {x} := by
    ext z
    have g := congrArg (fun n : ℕ => n.testBit z) e
    change (code i &&& code j).testBit z = (2^x : ℕ).testBit z at g
    rw [Nat.testBit_and,Nat.testBit_two_pow,Bool.eq_iff_iff,Bool.and_eq_true,
      decide_eq_true_eq] at g
    rw [mem_inter,mem_singleton,r,r,mem_filter,mem_filter]
    grind
  have g : x ∈ r i ∩ r j := by rw [h]; simp
  exact ⟨(mem_inter.mp g).1,(mem_inter.mp g).2,fun y ne t =>
    ne (mem_singleton.mp (h ▸ (mem_inter.mpr t : y ∈ r i ∩ r j)))⟩

theorem on_list (p : y ∈ r i) (n : y ≠ x) : y ∈ petal x i := by
  rw [r,mem_filter] at p
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp p.1),
    by simp [p.2,n]⟩

theorem wild (p : y ∈ D) (n : y ≠ x) : y ∈ petal x 175 :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp p),by simp [n]⟩

theorem pair_ok (h : twoOK x i j) (p : y ∈ petal x i) (q : z ∈ petal x j) : trio x y z :=
  List.all_eq_true.mp (List.all_eq_true.mp h _ p) _ q

theorem full_ok (h : allOK x i j k) (p : y ∈ petal x i) (q : z ∈ petal x j)
    (r' : w ∈ petal x k) : quad x y z w ∧ quad x z y w ∧ quad x w y z := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ p) _ q) _ r'
  simpa only [Bool.and_eq_true,and_assoc] using a

end
section
variable {x y z : ℕ}
theorem three_law (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (yn : y ≠ x) (zn : z ≠ x) : trio x y z := by
  by_contra fail
  have alt {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (li : i ∉ L) (lj : j ∉ L) (ij : i ≠ j)
      (e : (code i &&& code j) = 2^x) (ck : twoOK x i j) :
      (y ∈ r i ∨ z ∈ r i) ↔ ¬ (y ∈ r j ∨ z ∈ r j) := by
    obtain ⟨xi,xj,apart⟩ := crosses hx e
    constructor
    · rintro (p|p) (q|q)
      · exact apart y yn ⟨p,q⟩
      · exact fail (pair_ok ck (on_list p yn) (on_list q zn))
      · exact fail (swap_trio (pair_ok ck (on_list p zn) (on_list q yn)))
      · exact apart z zn ⟨p,q⟩
    · intro q
      by_contra p
      apply fail
      rw [trio,Bool.or_eq_true]
      left
      apply manyTwo ij
      · exact (triBit hx hy hz hi li).mpr ⟨iff_of_true xi (not_or.mp p).1,iff_of_true xi (not_or.mp p).2⟩
      · exact (triBit hx hy hz hj lj).mpr ⟨iff_of_true xj (not_or.mp q).1,iff_of_true xj (not_or.mp q).2⟩
  obtain ⟨i,j,k,ok⟩ := base hx
  obtain ⟨hi,hj,li,lj,ij,a,b,u,v,w,_⟩ := of_decide_eq_true ok
  have p := alt (mem_range.mpr hi) (mem_range.mpr hj) li lj ij a u
  rcases b with rfl|⟨hk,lk,ik,jk,b,c⟩
  · have no {s : ℕ} (hs : twoOK x s 175) : ¬(y ∈ r s ∨ z ∈ r s) := by
      rintro (q|q)
      · exact fail (pair_ok hs (on_list q yn) (wild hz zn))
      · exact fail (swap_trio (pair_ok hs (on_list q zn) (wild hy yn)))
    exact no v (p.mpr (no w))
  · have q := alt (mem_range.mpr hi) (mem_range.mpr hk) li lk ik b v
    have t := alt (mem_range.mpr hj) (mem_range.mpr hk) lj lk jk c w
    grind only
end
section
variable {x y z w : ℕ}
def alone (x y z w : ℕ) :=
  ∃ i ∈ I, i ∉ L ∧ x ∈ r i ∧ y ∉ r i ∧ z ∉ r i ∧ w ∉ r i
theorem centered (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (yn : y ≠ x) (zn : z ≠ x) (wn : w ≠ x) (no : ¬ alone x y z w) : quad x y z w := by
  obtain ⟨i,j,k,ok⟩ := base hx
  obtain ⟨ii,jj,li,lj,_,a,b,_,_,_,ck⟩ := of_decide_eq_true ok
  obtain ⟨xi,xj,ij⟩ := crosses hx a
  have places {s : ℕ} (hr : s ∈ I) (lr : s ∉ L) (xr : x ∈ r s) :
      y ∈ r s ∨ z ∈ r s ∨ w ∈ r s := by
    by_contra! no'
    exact no ⟨s,hr,lr,xr,no'⟩
  have pi := places (mem_range.mpr ii) li xi
  have pj := places (mem_range.mpr jj) lj xj
  have a1 := ij y yn
  have a2 := ij z zn
  have a3 := ij w wn
  have all :
      (y ∈ r i ∧ z ∈ r j ∧ w ∈ petal x k) ∨
      (y ∈ r i ∧ w ∈ r j ∧ z ∈ petal x k) ∨
      (z ∈ r i ∧ y ∈ r j ∧ w ∈ petal x k) ∨
      (z ∈ r i ∧ w ∈ r j ∧ y ∈ petal x k) ∨
      (w ∈ r i ∧ y ∈ r j ∧ z ∈ petal x k) ∨
      (w ∈ r i ∧ z ∈ r j ∧ y ∈ petal x k) := by
    rcases b with rfl|⟨kk,lk,_,_,b,c⟩
    · have d1 := wild hy yn
      have d2 := wild hz zn
      have d3 := wild hw wn
      grind (splits := 15) only
    · obtain ⟨_,xk,ik⟩ := crosses hx b
      have jk := (crosses hx c).2.2
      have pk := places (mem_range.mpr kk) lk xk
      have b1 := ik y yn
      have b2 := ik z zn
      have b3 := ik w wn
      have c1 := jk y yn
      have c2 := jk z zn
      have c3 := jk w wn
      have d1 : y ∈ r k → y ∈ petal x k := fun p => on_list p yn
      have d2 : z ∈ r k → z ∈ petal x k := fun p => on_list p zn
      have d3 : w ∈ r k → w ∈ petal x k := fun p => on_list p wn
      grind (splits := 18) only
  rcases all with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact (full_ok ck (on_list p yn) (on_list q zn) r).1
  · exact swap_last (full_ok ck (on_list p yn) (on_list q wn) r).1
  · exact (full_ok ck (on_list p zn) (on_list q yn) r).2.1
  · exact (full_ok ck (on_list p zn) (on_list q wn) r).2.2
  · exact swap_last (full_ok ck (on_list p wn) (on_list q yn) r).2.1
  · exact swap_last (full_ok ck (on_list p wn) (on_list q zn) r).2.2

theorem four_law 
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (wx : w ≠ x) (wy : w ≠ y) :
    quad x y z w := by
  by_cases p : alone x y z w
  · by_cases q : alone y x z w
    · obtain ⟨i,hi,li,xi,yi,zi,wi⟩ := p
      obtain ⟨j,hj,lj,yj,xj,zj,wj⟩ := q
      have d : i ≠ j := fun e => xj (e ▸ xi)
      rw [quad,Bool.or_eq_true]
      left
      apply manyTwo d
      · exact (quadBit hx hy hz hw hi li).mpr ⟨iff_of_true xi yi,fun s => zi (s.mpr wi)⟩
      · exact (quadBit hx hy hz hw hj lj).mpr ⟨iff_of_false xj (not_not.mpr yj),fun s => zj (s.mpr wj)⟩
    · exact swap_first (centered hy hx hz hw xy yz.symm wy q)
  · exact centered hx hy hz hw xy.symm xz.symm wx p
end

end Petal
end F

namespace F
open Finset
open scoped Classical
namespace Petal
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem code_sep : ∀ i ∈ range 175, ∀ j ∈ range 175, code i = code j → i = j := by
  decide +kernel

theorem inj_r {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (he : r i = r j) : i = j := by
  apply code_sep i hi j hj
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have hh : x ∈ r i ↔ x ∈ r j := by rw [he]
    simpa [r,hd] using hh
  unfold code
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  simp [hx]

section
variable {t : ℕ × ℕ × ℕ × ℕ} {i : ℕ}
set_option maxRecDepth 8192 in
theorem view (ht : t ∈ allT) :
    (seen t).testBit i ↔ i ∈ I \ L ∧ hit (r i) t := by
  obtain ⟨x,y,z,w⟩ := t
  simp only [allT,mem_product] at ht
  obtain ⟨hx,hy,hz,hw⟩ := ht
  by_cases e : x = z
  · subst z
    simp only [seen,hit,ite_true]
    constructor
    · intro h
      have p := h
      rw [tBits,Nat.testBit_and,Bool.and_eq_true] at p
      obtain ⟨hi,li⟩ := active hx hy p.1
      exact ⟨mem_sdiff.mpr ⟨hi,li⟩,(triBit hx hy hw hi li).mp h⟩
    · rintro ⟨hi,h⟩
      exact (triBit hx hy hw (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).mpr h
  simp only [seen,hit,e,ite_false]
  constructor
  · intro h
    have p := h
    simp only [qBits,less] at p
    obtain ⟨hi,li⟩ := active hx hy p.1
    exact ⟨mem_sdiff.mpr ⟨hi,li⟩,(quadBit hx hy hz hw hi li).mp h⟩
  · rintro ⟨hi,h⟩
    exact (quadBit hx hy hz hw (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).mpr h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sparse (ht : t ∈ allT) (hc : (B.filter fun V => hit V t).card < 2) :
    many (seen t) = false := by
  by_cases n : seen t = 0
  · simp [n,many]
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero n
  have eq : seen t = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases d : i = j
    · subst j; rw [hi,decide_eq_true rfl]
    rw [decide_eq_false d]
    apply Bool.eq_false_iff.mpr
    intro hj
    obtain ⟨ui,vi⟩ := (view (i := i) ht).mp hi
    obtain ⟨uj,vj⟩ := (view (i := j) ht).mp hj
    have neq : r i ≠ r j := fun h => d (inj_r (mem_sdiff.mp ui).1 (mem_sdiff.mp uj).1 h)
    exact (Nat.not_le.mpr hc) (one_lt_card.mpr ⟨r i,mem_filter.mpr ⟨mem_image_of_mem r ui,vi⟩,
      r j,mem_filter.mpr ⟨mem_image_of_mem r uj,vj⟩,neq⟩)
  have h := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo n).mpr ⟨i,eq⟩
  simp [many,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem unique (ht : t ∈ allT) (hn : seen t ≠ 0) (hs : many (seen t) = false) :
    (B.filter fun V => hit V t).card = 1 := by
  obtain ⟨k,hk⟩ := powBit hn hs
  have eq (i : ℕ) : i ∈ I \ L ∧ hit (r i) t ↔ k = i := by
    rw [← view (i := i) ht,hk,Nat.testBit_two_pow,decide_eq_true_eq]
  refine card_eq_one.mpr ⟨r k,?_⟩
  ext V
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨h,p⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact congrArg r ((eq i).mp ⟨hi,p⟩).symm
  · rintro rfl
    obtain ⟨h,p⟩ := (eq k).mpr rfl
    exact ⟨mem_image_of_mem r h,p⟩
end
end Petal
end F

namespace F
open Finset
open scoped Classical
namespace Petal
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem facts {i : ℕ} (hi : i ∈ range 1432) :
    addr (bad i) = i ∧ rightShape (bad i) = true ∧ seen (bad i) ≠ 0 ∧
    many (seen (bad i)) = false ∧ ((bad i).1 = (bad i).2.2.1 ↔ i < 1321) := by
  have h := List.all_eq_true.mp verify_ok i (List.mem_range.mpr (mem_range.mp hi))
  simp only [verify,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  exact ⟨a,b,c,by simpa using d,by simpa using Bool.eq_iff_iff.mp e⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem listed {i : ℕ} (hi : i ∈ range 1432) :
    bad i ∈ need ∧ (B.filter fun V => hit V (bad i)).card = 1 := by
  obtain ⟨_,hr,hn,hs,_⟩ := facts hi
  generalize e : bad i = t at hr hn hs ⊢
  obtain ⟨x,y,z,w⟩ := t
  obtain ⟨hx,hy,hz,hw,h⟩ := of_decide_eq_true hr
  have mem : (x,y,z,w) ∈ allT := by
    simp only [allT,mem_product,D,mem_range]
    exact ⟨hx,hy,hz,hw⟩
  have c := unique mem hn hs
  exact ⟨mem_filter.mpr ⟨mem,h,by rw [c];decide⟩,c⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem complete (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ need) : found t = true := by
  obtain ⟨x,y,z,w⟩ := t
  obtain ⟨mem,h,hc⟩ := mem_filter.mp ht
  have hs := sparse mem hc
  simp only [allT,mem_product] at mem
  obtain ⟨hx,hy,hz,hw⟩ := mem
  rcases h with ⟨rfl,xy,xw,yw⟩|h
  · have g := three_law hx hy hw (Ne.symm xy) (Ne.symm xw)
    simp only [seen,ite_true] at hs
    simpa only [trio,hs,Bool.false_or,triKey,min_eq_left yw.le,max_eq_right yw.le] using g
  · obtain ⟨xy,zw,xz,xw,yz,yw⟩ := h
    have g := four_law hx hy hz hw xy.ne xz yz (Ne.symm xw) (Ne.symm yw)
    simp only [seen,xz,ite_false] at hs
    have p : proper x y z w := ⟨xy,zw,xz,xw,yz,yw⟩
    simpa only [quad,hs,Bool.false_or,quadKey,min_eq_left xy.le,max_eq_right xy.le,
      min_eq_left zw.le,max_eq_right zw.le,exceptionQ,decide_eq_false (not_not.mpr p)] using g
end Petal

open Petal
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem need_eq : need = (range 1432).image bad := by
  ext t
  rw [mem_image]
  constructor
  · intro ht
    have h := complete t ht
    simp only [found,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact ⟨addr t,mem_range.mpr h.1,h.2⟩
  · rintro ⟨i,hi,rfl⟩
    exact (listed hi).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bad_inj : Set.InjOn bad (↑(range 1432) : Set ℕ) := by
  intro i hi j hj h
  exact (facts hi).1.symm.trans ((congrArg addr h).trans (facts hj).1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem need_card : need.card = 1432 := by
  rw [need_eq,card_image_of_injOn bad_inj,card_range]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem need_three : (need.filter fun a => a.1 = a.2.2.1).card = 1321 := by
  have sub : range 1321 ⊆ range 1432 := range_mono (by decide)
  have eq : (need.filter fun a => a.1 = a.2.2.1) = (range 1321).image bad := by
    ext t
    rw [mem_filter,need_eq]
    constructor
    · rintro ⟨h,g⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i,mem_range.mpr ((facts hi).2.2.2.2.mp g),rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨mem_image_of_mem bad (sub hi),(facts (sub hi)).2.2.2.2.mpr (mem_range.mp hi)⟩
  rw [eq,card_image_of_injOn (bad_inj.mono (show (↑(range 1321) : Set ℕ) ⊆ ↑(range 1432) from sub)),
    card_range]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem need_one : ∀ a ∈ need, (B.filter fun V => hit V a).card = 1 := by
  intro a ha
  rw [need_eq] at ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact (listed hi).2
end F
