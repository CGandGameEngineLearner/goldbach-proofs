module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Data

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private def r035_008_384Parts : List Piece :=
  [⟨4395008,[⟨⟨33,52⟩,false,4395008⟩],[⟨⟨7,57⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨33,35⟩,true,0⟩,⟨⟨35,37⟩,false,8790016⟩,⟨⟨37,39⟩,false,8790016⟩,⟨⟨39,41⟩,false,8790016⟩,⟨⟨41,43⟩,false,8790016⟩],[⟨⟨1,31⟩,false,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,53⟩,true,0⟩,⟨⟨53,61⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,64⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩]

private theorem r035_008_384 : Block grid 35 8 384 385 69 :=
  single grid 35 8 384 69 ⟨1310720000,⟨1309760000,1310720000⟩,⟨-48300000,60000⟩,⟨-55923000,-41889000⟩,⟨-192600000,-189795000⟩,⟨-51282000,-39528000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_384Parts (by decide +kernel)

private def r035_008_385Parts : List Piece :=
  [⟨4395008,[⟨⟨25,34⟩,false,4395008⟩,⟨⟨34,52⟩,false,4395008⟩],[⟨⟨8,57⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,8790016⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,false,8790016⟩,⟨⟨39,40⟩,false,8790016⟩,⟨⟨40,41⟩,false,8790016⟩,⟨⟨41,42⟩,false,8790016⟩],[⟨⟨1,31⟩,false,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,53⟩,true,0⟩,⟨⟨53,61⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩,⟨⟨63,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩]⟩]

private theorem r035_008_385 : Block grid 35 8 385 386 69 :=
  single grid 35 8 385 69 ⟨1310720000,⟨1307100000,1309880000⟩,⟨-96480000,-48180000⟩,⟨-60534000,-46590000⟩,⟨-193068000,-190410000⟩,⟨-48948000,-37161000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_385Parts (by decide +kernel)

private def r035_008_386Parts : List Piece :=
  [⟨4395008,[⟨⟨34,51⟩,false,4395008⟩],[⟨⟨9,57⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨36,37⟩,false,8790016⟩],[⟨⟨2,31⟩,false,0⟩,⟨⟨31,46⟩,false,0⟩,⟨⟨46,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨60,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩]

private theorem r035_008_386 : Block grid 35 8 386 387 60 :=
  single grid 35 8 386 60 ⟨1310720000,⟨1302660000,1307220000⟩,⟨-144520000,-96360000⟩,⟨-65106000,-51264000⟩,⟨-193512000,-190995000⟩,⟨-46608000,-34791000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_386Parts (by decide +kernel)

private def r035_008_387Parts : List Piece :=
  [⟨4395008,[⟨⟨35,51⟩,false,4395008⟩],[⟨⟨10,57⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨3,32⟩,false,0⟩,⟨⟨32,46⟩,false,0⟩,⟨⟨46,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨60,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,35⟩,false,0⟩,⟨⟨35,53⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]

private theorem r035_008_387 : Block grid 35 8 387 388 58 :=
  single grid 35 8 387 58 ⟨1310720000,⟨1296460000,1302780000⟩,⟨-192380000,-144400000⟩,⟨-69639000,-55905000⟩,⟨-193923000,-191553000⟩,⟨-44262000,-32412000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_387Parts (by decide +kernel)

private def r035_008_388Parts : List Piece :=
  [⟨4395008,[⟨⟨35,51⟩,false,4395008⟩],[⟨⟨11,57⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨4,33⟩,false,0⟩,⟨⟨33,47⟩,false,0⟩,⟨⟨47,54⟩,false,0⟩,⟨⟨54,58⟩,false,0⟩,⟨⟨58,60⟩,false,0⟩,⟨⟨60,61⟩,false,0⟩,⟨⟨61,62⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨60,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,35⟩,false,0⟩,⟨⟨35,53⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]

private theorem r035_008_388 : Block grid 35 8 388 389 58 :=
  single grid 35 8 388 58 ⟨1310720000,⟨1288500000,1296580000⟩,⟨-239960000,-192260000⟩,⟨-74130000,-60516000⟩,⟨-194307000,-192081000⟩,⟨-41907000,-30030000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_388Parts (by decide +kernel)

private def r035_008_389Parts : List Piece :=
  [⟨4395008,[⟨⟨36,50⟩,false,4395008⟩],[⟨⟨12,57⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨5,33⟩,false,0⟩,⟨⟨33,47⟩,false,0⟩,⟨⟨47,54⟩,false,0⟩,⟨⟨54,58⟩,false,0⟩,⟨⟨58,60⟩,false,0⟩,⟨⟨60,61⟩,false,0⟩,⟨⟨61,62⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,false,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨60,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]

private theorem r035_008_389 : Block grid 35 8 389 390 57 :=
  single grid 35 8 389 57 ⟨1310720000,⟨1278800000,1288620000⟩,⟨-287240000,-239840000⟩,⟨-78576000,-65088000⟩,⟨-194661000,-192582000⟩,⟨-39546000,-27645000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_389Parts (by decide +kernel)

private def r035_008_390Parts : List Piece :=
  [⟨4395008,[⟨⟨36,49⟩,false,4395008⟩],[⟨⟨13,57⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨6,34⟩,false,0⟩,⟨⟨34,48⟩,false,0⟩,⟨⟨48,55⟩,false,0⟩,⟨⟨55,58⟩,false,0⟩,⟨⟨58,60⟩,false,0⟩,⟨⟨60,61⟩,false,0⟩,⟨⟨61,62⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,false,0⟩,⟨⟨48,56⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]

private theorem r035_008_390 : Block grid 35 8 390 391 56 :=
  single grid 35 8 390 56 ⟨1310720000,⟨1267360000,1278920000⟩,⟨-334100000,-287120000⟩,⟨-82977000,-69621000⟩,⟨-194985000,-193050000⟩,⟨-37179000,-25254000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_390Parts (by decide +kernel)

private def r035_008_391Parts : List Piece :=
  [⟨4395008,[⟨⟨36,48⟩,false,4395008⟩],[⟨⟨14,56⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨7,34⟩,false,0⟩,⟨⟨34,47⟩,false,0⟩,⟨⟨47,54⟩,false,0⟩,⟨⟨54,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨1,33⟩,false,0⟩,⟨⟨33,49⟩,false,0⟩,⟨⟨49,57⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩]

private theorem r035_008_391 : Block grid 35 8 391 392 53 :=
  single grid 35 8 391 53 ⟨1310720000,⟨1254220000,1267480000⟩,⟨-380540000,-333980000⟩,⟨-87324000,-74112000⟩,⟨-195282000,-193494000⟩,⟨-34809000,-22860000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_391Parts (by decide +kernel)

private def r035_008_392Parts : List Piece :=
  [⟨4395008,[⟨⟨32,37⟩,false,4395008⟩,⟨⟨37,47⟩,false,4395008⟩],[⟨⟨15,56⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨8,34⟩,false,0⟩,⟨⟨34,47⟩,false,0⟩,⟨⟨47,54⟩,false,0⟩,⟨⟨54,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨2,34⟩,false,0⟩,⟨⟨34,50⟩,false,0⟩,⟨⟨50,58⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩]

private theorem r035_008_392 : Block grid 35 8 392 393 53 :=
  single grid 35 8 392 53 ⟨1310720000,⟨1239360000,1254340000⟩,⟨-426440000,-380420000⟩,⟨-91623000,-78558000⟩,⟨-195546000,-193905000⟩,⟨-32430000,-20460000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_392Parts (by decide +kernel)

private def r035_008_393Parts : List Piece :=
  [⟨4395008,[⟨⟨33,37⟩,false,4395008⟩,⟨⟨37,41⟩,false,4395008⟩,⟨⟨41,46⟩,false,4395008⟩],[⟨⟨16,56⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨9,35⟩,false,0⟩,⟨⟨35,48⟩,false,0⟩,⟨⟨48,54⟩,false,0⟩,⟨⟨54,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨3,34⟩,false,0⟩,⟨⟨34,50⟩,false,0⟩,⟨⟨50,58⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩]

private theorem r035_008_393 : Block grid 35 8 393 394 52 :=
  single grid 35 8 393 52 ⟨1310720000,⟨1222820000,1239480000⟩,⟨-471780000,-426320000⟩,⟨-95865000,-82959000⟩,⟨-195783000,-194289000⟩,⟨-30048000,-18060000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_393Parts (by decide +kernel)

private def r035_008_394Parts : List Piece :=
  [⟨4395008,[⟨⟨32,33⟩,false,4395008⟩,⟨⟨33,35⟩,false,4395008⟩,⟨⟨35,38⟩,false,4395008⟩,⟨⟨38,41⟩,false,4395008⟩,⟨⟨41,44⟩,false,4395008⟩],[⟨⟨18,55⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨10,35⟩,false,0⟩,⟨⟨35,48⟩,false,0⟩,⟨⟨48,54⟩,false,0⟩,⟨⟨54,57⟩,false,0⟩,⟨⟨57,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨4,35⟩,false,0⟩,⟨⟨35,50⟩,false,0⟩,⟨⟨50,58⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩]⟩]

private theorem r035_008_394 : Block grid 35 8 394 395 49 :=
  single grid 35 8 394 49 ⟨1310720000,⟨1204640000,1222940000⟩,⟨-516460000,-471660000⟩,⟨-100047000,-87306000⟩,⟨-195990000,-194643000⟩,⟨-27663000,-15657000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_394Parts (by decide +kernel)

private def r035_008_395Parts : List Piece :=
  [⟨4395008,[⟨⟨36,37⟩,false,4395008⟩,⟨⟨37,38⟩,false,4395008⟩,⟨⟨38,39⟩,false,4395008⟩,⟨⟨39,40⟩,false,4395008⟩],[⟨⟨19,55⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨11,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,54⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨5,35⟩,false,0⟩,⟨⟨35,50⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,41⟩,false,0⟩]⟩]

private theorem r035_008_395 : Block grid 35 8 395 396 40 :=
  single grid 35 8 395 40 ⟨1310720000,⟨1184800000,1204760000⟩,⟨-560460000,-516340000⟩,⟨-104172000,-91605000⟩,⟨-196167000,-194967000⟩,⟨-25272000,-13251000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_395Parts (by decide +kernel)

private def r035_008_396Parts : List Piece :=
  [⟨70320128,[],[⟨⟨20,54⟩,false,0⟩]⟩]

private theorem r035_008_396 : Block grid 35 8 396 397 34 :=
  single grid 35 8 396 34 ⟨1310720000,⟨1163380000,1184920000⟩,⟨-603680000,-560340000⟩,⟨-108231000,-95847000⟩,⟨-196317000,-195264000⟩,⟨-22878000,-10842000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_396Parts (by decide +kernel)

private def r035_008_397Parts : List Piece :=
  [⟨70320128,[],[⟨⟨22,53⟩,false,0⟩]⟩]

private theorem r035_008_397 : Block grid 35 8 397 398 31 :=
  single grid 35 8 397 31 ⟨1310720000,⟨1140380000,1163500000⟩,⟨-646100000,-603560000⟩,⟨-112227000,-100029000⟩,⟨-196434000,-195528000⟩,⟨-20478000,-8433000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_397Parts (by decide +kernel)

private def r035_008_398Parts : List Piece :=
  [⟨70320128,[],[⟨⟨23,53⟩,false,0⟩]⟩]

private theorem r035_008_398 : Block grid 35 8 398 399 30 :=
  single grid 35 8 398 30 ⟨1310720000,⟨1115820000,1140500000⟩,⟨-687640000,-645980000⟩,⟨-116157000,-104154000⟩,⟨-196524000,-195765000⟩,⟨-18078000,-6021000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_398Parts (by decide +kernel)

private def r035_008_399Parts : List Piece :=
  [⟨70320128,[],[⟨⟨25,52⟩,false,0⟩]⟩]

private theorem r035_008_399 : Block grid 35 8 399 400 27 :=
  single grid 35 8 399 27 ⟨1310720000,⟨1089760000,1115940000⟩,⟨-728240000,-687520000⟩,⟨-120015000,-108213000⟩,⟨-196581000,-195972000⟩,⟨-15675000,-3609000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_399Parts (by decide +kernel)

private def r035_008_400Parts : List Piece :=
  [⟨70320128,[],[⟨⟨27,50⟩,false,0⟩]⟩]

private theorem r035_008_400 : Block grid 35 8 400 401 23 :=
  single grid 35 8 400 23 ⟨1310720000,⟨1062220000,1089880000⟩,⟨-767860000,-728120000⟩,⟨-123798000,-112209000⟩,⟨-196608000,-196149000⟩,⟨-13269000,-1197000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_400Parts (by decide +kernel)

private def r035_008_401Parts : List Piece :=
  [⟨70320128,[],[⟨⟨29,49⟩,false,0⟩]⟩]

private theorem r035_008_401 : Block grid 35 8 401 402 20 :=
  single grid 35 8 401 20 ⟨1310720000,⟨1033240000,1062340000⟩,⟨-806440000,-767740000⟩,⟨-127512000,-116139000⟩,⟨-196608000,-196299000⟩,⟨-10860000,1215000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_401Parts (by decide +kernel)

private def r035_008_402Parts : List Piece :=
  [⟨70320128,[],[⟨⟨32,47⟩,false,0⟩]⟩]

private theorem r035_008_402 : Block grid 35 8 402 403 15 :=
  single grid 35 8 402 15 ⟨1310720000,⟨1002860000,1033360000⟩,⟨-843940000,-806320000⟩,⟨-131145000,-119997000⟩,⟨-196608000,-196416000⟩,⟨-8451000,3627000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_402Parts (by decide +kernel)

private def r035_008_403Parts : List Piece :=
  [⟨70320128,[],[⟨⟨35,45⟩,false,0⟩]⟩]

private theorem r035_008_403 : Block grid 35 8 403 404 10 :=
  single grid 35 8 403 10 ⟨1310720000,⟨971100000,1002980000⟩,⟨-880280000,-843820000⟩,⟨-134700000,-123780000⟩,⟨-196608000,-196506000⟩,⟨-6039000,6039000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_403Parts (by decide +kernel)

private def r035_008_404Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_404 : Block grid 35 8 404 405 0 :=
  single grid 35 8 404 0 ⟨1310720000,⟨938060000,971220000⟩,⟨-915420000,-880160000⟩,⟨-138174000,-127494000⟩,⟨-196608000,-196416000⟩,⟨-3627000,8451000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_404Parts (by decide +kernel)

private def r035_008_405Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_405 : Block grid 35 8 405 406 0 :=
  single grid 35 8 405 0 ⟨1310720000,⟨903720000,938180000⟩,⟨-949340000,-915300000⟩,⟨-141567000,-131127000⟩,⟨-196608000,-196299000⟩,⟨-1215000,10860000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_405Parts (by decide +kernel)

private def r035_008_406Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_406 : Block grid 35 8 406 407 0 :=
  single grid 35 8 406 0 ⟨1310720000,⟨868180000,903840000⟩,⟨-981960000,-949220000⟩,⟨-144873000,-134682000⟩,⟨-196608000,-196149000⟩,⟨1197000,13269000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_406Parts (by decide +kernel)

private def r035_008_407Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_407 : Block grid 35 8 407 408 0 :=
  single grid 35 8 407 0 ⟨1310720000,⟨831440000,868300000⟩,⟨-1013260000,-981840000⟩,⟨-148089000,-138156000⟩,⟨-196581000,-195972000⟩,⟨3609000,15675000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_407Parts (by decide +kernel)

private def r035_008_408Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_408 : Block grid 35 8 408 409 0 :=
  single grid 35 8 408 0 ⟨1310720000,⟨793580000,831560000⟩,⟨-1043160000,-1013140000⟩,⟨-151218000,-141549000⟩,⟨-196524000,-195765000⟩,⟨6021000,18078000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_408Parts (by decide +kernel)

private def r035_008_409Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_409 : Block grid 35 8 409 410 0 :=
  single grid 35 8 409 0 ⟨1310720000,⟨754660000,793700000⟩,⟨-1071680000,-1043040000⟩,⟨-154257000,-144855000⟩,⟨-196434000,-195528000⟩,⟨8433000,20478000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_409Parts (by decide +kernel)

private def r035_008_410Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_410 : Block grid 35 8 410 411 0 :=
  single grid 35 8 410 0 ⟨1310720000,⟨714700000,754780000⟩,⟨-1098720000,-1071560000⟩,⟨-157203000,-148071000⟩,⟨-196317000,-195264000⟩,⟨10842000,22878000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_410Parts (by decide +kernel)

private def r035_008_411Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_411 : Block grid 35 8 411 412 0 :=
  single grid 35 8 411 0 ⟨1310720000,⟨673780000,714820000⟩,⟨-1124300000,-1098600000⟩,⟨-160053000,-151200000⟩,⟨-196167000,-194967000⟩,⟨13251000,25272000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_411Parts (by decide +kernel)

private def r035_008_412Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_412 : Block grid 35 8 412 413 0 :=
  single grid 35 8 412 0 ⟨1310720000,⟨631940000,673900000⟩,⟨-1148340000,-1124180000⟩,⟨-162807000,-154239000⟩,⟨-195990000,-194643000⟩,⟨15657000,27663000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_412Parts (by decide +kernel)

private def r035_008_413Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_413 : Block grid 35 8 413 414 0 :=
  single grid 35 8 413 0 ⟨1310720000,⟨589240000,632060000⟩,⟨-1170820000,-1148220000⟩,⟨-165465000,-157185000⟩,⟨-195783000,-194289000⟩,⟨18060000,30048000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_413Parts (by decide +kernel)

private def r035_008_414Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_414 : Block grid 35 8 414 415 0 :=
  single grid 35 8 414 0 ⟨1310720000,⟨545760000,589360000⟩,⟨-1191720000,-1170700000⟩,⟨-168021000,-160035000⟩,⟨-195546000,-193905000⟩,⟨20460000,32430000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_414Parts (by decide +kernel)

private def r035_008_415Parts : List Piece :=
  [⟨70320128,[],[]⟩]

private theorem r035_008_415 : Block grid 35 8 415 416 0 :=
  single grid 35 8 415 0 ⟨1310720000,⟨501520000,545880000⟩,⟨-1211000000,-1191600000⟩,⟨-170475000,-162789000⟩,⟨-195282000,-193494000⟩,⟨22860000,34809000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_415Parts (by decide +kernel)

private theorem partA035W008R384_0_0 : Block grid 35 8 384 386 138 :=
  SexticBands.join (i:=384) (j:=385) (k:=386) (u:=69) (v:=69) r035_008_384 r035_008_385

private theorem partA035W008R384_0_1 : Block grid 35 8 386 388 118 :=
  SexticBands.join (i:=386) (j:=387) (k:=388) (u:=60) (v:=58) r035_008_386 r035_008_387

private theorem partA035W008R384_0_2 : Block grid 35 8 388 390 115 :=
  SexticBands.join (i:=388) (j:=389) (k:=390) (u:=58) (v:=57) r035_008_388 r035_008_389

private theorem partA035W008R384_0_3 : Block grid 35 8 390 392 109 :=
  SexticBands.join (i:=390) (j:=391) (k:=392) (u:=56) (v:=53) r035_008_390 r035_008_391

private theorem partA035W008R384_0_4 : Block grid 35 8 392 394 105 :=
  SexticBands.join (i:=392) (j:=393) (k:=394) (u:=53) (v:=52) r035_008_392 r035_008_393

private theorem partA035W008R384_0_5 : Block grid 35 8 394 396 89 :=
  SexticBands.join (i:=394) (j:=395) (k:=396) (u:=49) (v:=40) r035_008_394 r035_008_395

private theorem partA035W008R384_0_6 : Block grid 35 8 396 398 65 :=
  SexticBands.join (i:=396) (j:=397) (k:=398) (u:=34) (v:=31) r035_008_396 r035_008_397

private theorem partA035W008R384_0_7 : Block grid 35 8 398 400 57 :=
  SexticBands.join (i:=398) (j:=399) (k:=400) (u:=30) (v:=27) r035_008_398 r035_008_399

private theorem partA035W008R384_0_8 : Block grid 35 8 400 402 43 :=
  SexticBands.join (i:=400) (j:=401) (k:=402) (u:=23) (v:=20) r035_008_400 r035_008_401

private theorem partA035W008R384_0_9 : Block grid 35 8 402 404 25 :=
  SexticBands.join (i:=402) (j:=403) (k:=404) (u:=15) (v:=10) r035_008_402 r035_008_403

private theorem partA035W008R384_0_10 : Block grid 35 8 404 406 0 :=
  SexticBands.join (i:=404) (j:=405) (k:=406) (u:=0) (v:=0) r035_008_404 r035_008_405

private theorem partA035W008R384_0_11 : Block grid 35 8 406 408 0 :=
  SexticBands.join (i:=406) (j:=407) (k:=408) (u:=0) (v:=0) r035_008_406 r035_008_407

private theorem partA035W008R384_0_12 : Block grid 35 8 408 410 0 :=
  SexticBands.join (i:=408) (j:=409) (k:=410) (u:=0) (v:=0) r035_008_408 r035_008_409

private theorem partA035W008R384_0_13 : Block grid 35 8 410 412 0 :=
  SexticBands.join (i:=410) (j:=411) (k:=412) (u:=0) (v:=0) r035_008_410 r035_008_411

private theorem partA035W008R384_0_14 : Block grid 35 8 412 414 0 :=
  SexticBands.join (i:=412) (j:=413) (k:=414) (u:=0) (v:=0) r035_008_412 r035_008_413

private theorem partA035W008R384_0_15 : Block grid 35 8 414 416 0 :=
  SexticBands.join (i:=414) (j:=415) (k:=416) (u:=0) (v:=0) r035_008_414 r035_008_415

private theorem partA035W008R384_1_0 : Block grid 35 8 384 388 256 :=
  SexticBands.join (i:=384) (j:=386) (k:=388) (u:=138) (v:=118) partA035W008R384_0_0 partA035W008R384_0_1

private theorem partA035W008R384_1_1 : Block grid 35 8 388 392 224 :=
  SexticBands.join (i:=388) (j:=390) (k:=392) (u:=115) (v:=109) partA035W008R384_0_2 partA035W008R384_0_3

private theorem partA035W008R384_1_2 : Block grid 35 8 392 396 194 :=
  SexticBands.join (i:=392) (j:=394) (k:=396) (u:=105) (v:=89) partA035W008R384_0_4 partA035W008R384_0_5

private theorem partA035W008R384_1_3 : Block grid 35 8 396 400 122 :=
  SexticBands.join (i:=396) (j:=398) (k:=400) (u:=65) (v:=57) partA035W008R384_0_6 partA035W008R384_0_7

private theorem partA035W008R384_1_4 : Block grid 35 8 400 404 68 :=
  SexticBands.join (i:=400) (j:=402) (k:=404) (u:=43) (v:=25) partA035W008R384_0_8 partA035W008R384_0_9

private theorem partA035W008R384_1_5 : Block grid 35 8 404 408 0 :=
  SexticBands.join (i:=404) (j:=406) (k:=408) (u:=0) (v:=0) partA035W008R384_0_10 partA035W008R384_0_11

private theorem partA035W008R384_1_6 : Block grid 35 8 408 412 0 :=
  SexticBands.join (i:=408) (j:=410) (k:=412) (u:=0) (v:=0) partA035W008R384_0_12 partA035W008R384_0_13

private theorem partA035W008R384_1_7 : Block grid 35 8 412 416 0 :=
  SexticBands.join (i:=412) (j:=414) (k:=416) (u:=0) (v:=0) partA035W008R384_0_14 partA035W008R384_0_15

private theorem partA035W008R384_2_0 : Block grid 35 8 384 392 480 :=
  SexticBands.join (i:=384) (j:=388) (k:=392) (u:=256) (v:=224) partA035W008R384_1_0 partA035W008R384_1_1

private theorem partA035W008R384_2_1 : Block grid 35 8 392 400 316 :=
  SexticBands.join (i:=392) (j:=396) (k:=400) (u:=194) (v:=122) partA035W008R384_1_2 partA035W008R384_1_3

private theorem partA035W008R384_2_2 : Block grid 35 8 400 408 68 :=
  SexticBands.join (i:=400) (j:=404) (k:=408) (u:=68) (v:=0) partA035W008R384_1_4 partA035W008R384_1_5

private theorem partA035W008R384_2_3 : Block grid 35 8 408 416 0 :=
  SexticBands.join (i:=408) (j:=412) (k:=416) (u:=0) (v:=0) partA035W008R384_1_6 partA035W008R384_1_7

private theorem partA035W008R384_3_0 : Block grid 35 8 384 400 796 :=
  SexticBands.join (i:=384) (j:=392) (k:=400) (u:=480) (v:=316) partA035W008R384_2_0 partA035W008R384_2_1

private theorem partA035W008R384_3_1 : Block grid 35 8 400 416 68 :=
  SexticBands.join (i:=400) (j:=408) (k:=416) (u:=68) (v:=0) partA035W008R384_2_2 partA035W008R384_2_3

private theorem partA035W008R384_4_0 : Block grid 35 8 384 416 864 :=
  SexticBands.join (i:=384) (j:=400) (k:=416) (u:=796) (v:=68) partA035W008R384_3_0 partA035W008R384_3_1

theorem blockA035W008R384 : Block grid 35 8 384 416 864 := partA035W008R384_4_0

end EHP.Certificates.SexticBands.ThreeQuarters
