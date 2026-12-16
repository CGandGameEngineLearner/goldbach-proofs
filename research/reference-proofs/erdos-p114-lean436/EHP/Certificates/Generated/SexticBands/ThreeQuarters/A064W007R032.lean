module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Data

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private def r064_007_032Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,72⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨71,76⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨78,80⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,67⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩]⟩]

private theorem r064_007_032 : Block grid 64 7 32 33 128 :=
  single grid 64 7 32 128 ⟨1310720000,⟨1210880000,1228640000⟩,⟨456600000,501640000⟩,⟨181632000,186309000⟩,⟨-8451000,2421000⟩,⟨196416000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_032Parts (by decide +kernel)

private def r064_007_033Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,71⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,75⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,68⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]

private theorem r064_007_033 : Block grid 64 7 33 34 127 :=
  single grid 64 7 33 127 ⟨1310720000,⟨1228520000,1244620000⟩,⟨411080000,456720000⟩,⟨183423000,187797000⟩,⟨-6039000,4833000⟩,⟨196506000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_033Parts (by decide +kernel)

private def r064_007_034Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,69⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,74⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨75,78⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,60⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,69⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]

private theorem r064_007_034 : Block grid 64 7 34 35 128 :=
  single grid 64 7 34 128 ⟨1310720000,⟨1244500000,1258900000⟩,⟨365000000,411200000⟩,⟨185106000,189168000⟩,⟨-3627000,7245000⟩,⟨196464000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_034Parts (by decide +kernel)

private def r064_007_035Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,68⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,73⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨74,77⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,61⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,70⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩]⟩]

private theorem r064_007_035 : Block grid 64 7 35 36 127 :=
  single grid 64 7 35 127 ⟨1310720000,⟨1258780000,1271480000⟩,⟨318400000,365120000⟩,⟨186675000,190428000⟩,⟨-1215000,9654000⟩,⟨196362000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_035Parts (by decide +kernel)

private def r064_007_036Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨66,67⟩,true,0⟩,⟨⟨67,68⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,72⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,72⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩]⟩]

private theorem r064_007_036 : Block grid 64 7 36 37 126 :=
  single grid 64 7 36 126 ⟨1310720000,⟨1271360000,1282360000⟩,⟨271400000,318520000⟩,⟨188133000,191571000⟩,⟨1197000,12063000⟩,⟨196227000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_036Parts (by decide +kernel)

private def r064_007_037Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨64,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨68,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨72,75⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,63⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,73⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]

private theorem r064_007_037 : Block grid 64 7 37 38 126 :=
  single grid 64 7 37 126 ⟨1310720000,⟨1282240000,1291480000⟩,⟨224020000,271520000⟩,⟨189477000,192600000⟩,⟨3609000,14472000⟩,⟨196065000,196581000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_037Parts (by decide +kernel)

private def r064_007_038Parts : List Piece :=
  [⟨4395008,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨63,66⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨69,70⟩,true,0⟩,⟨⟨70,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,74⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]

private theorem r064_007_038 : Block grid 64 7 38 39 125 :=
  single grid 64 7 38 125 ⟨1310720000,⟨1291360000,1298840000⟩,⟨176320000,224140000⟩,⟨190704000,193512000⟩,⟨6021000,16875000⟩,⟨195873000,196524000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_038Parts (by decide +kernel)

private def r064_007_039Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,65⟩,true,0⟩]⟩]

private theorem r064_007_039 : Block grid 64 7 39 40 121 :=
  single grid 64 7 39 121 ⟨1310720000,⟨1298720000,1304460000⟩,⟨128400000,176440000⟩,⟨191820000,194307000⟩,⟨8433000,19278000⟩,⟨195651000,196434000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_039Parts (by decide +kernel)

private def r064_007_040Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩,⟨⟨63,64⟩,true,0⟩,⟨⟨64,65⟩,true,0⟩]⟩]

private theorem r064_007_040 : Block grid 64 7 40 41 121 :=
  single grid 64 7 40 121 ⟨1310720000,⟨1304340000,1308300000⟩,⟨80300000,128520000⟩,⟨192819000,194985000⟩,⟨10842000,21678000⟩,⟨195399000,196317000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_040Parts (by decide +kernel)

private def r064_007_041Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩]⟩]

private theorem r064_007_041 : Block grid 64 7 41 42 120 :=
  single grid 64 7 41 120 ⟨1310720000,⟨1308180000,1310380000⟩,⟨32100000,80420000⟩,⟨193704000,195546000⟩,⟨13251000,24075000⟩,⟨195120000,196167000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_041Parts (by decide +kernel)

private def r064_007_042Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩]⟩]

private theorem r064_007_042 : Block grid 64 7 42 43 119 :=
  single grid 64 7 42 119 ⟨1310720000,⟨1310260000,1310720000⟩,⟨-16140000,32220000⟩,⟨194469000,195990000⟩,⟨15657000,26466000⟩,⟨194808000,195990000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_042Parts (by decide +kernel)

private def r064_007_043Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩]

private theorem r064_007_043 : Block grid 64 7 43 44 117 :=
  single grid 64 7 43 117 ⟨1310720000,⟨1309080000,1310680000⟩,⟨-64360000,-16020000⟩,⟨195120000,196317000⟩,⟨18060000,28857000⟩,⟨194469000,195783000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_043Parts (by decide +kernel)

private def r064_007_044Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩]⟩]

private theorem r064_007_044 : Block grid 64 7 44 45 117 :=
  single grid 64 7 44 117 ⟨1310720000,⟨1305820000,1309200000⟩,⟨-112500000,-64240000⟩,⟨195651000,196524000⟩,⟨20460000,31239000⟩,⟨194100000,195546000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_044Parts (by decide +kernel)

private def r064_007_045Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩]⟩]

private theorem r064_007_045 : Block grid 64 7 45 46 116 :=
  single grid 64 7 45 116 ⟨1310720000,⟨1300800000,1305940000⟩,⟨-160500000,-112380000⟩,⟨196065000,196608000⟩,⟨22860000,33621000⟩,⟨193704000,195282000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_045Parts (by decide +kernel)

private def r064_007_046Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩]⟩]

private theorem r064_007_046 : Block grid 64 7 46 47 113 :=
  single grid 64 7 46 113 ⟨1310720000,⟨1294000000,1300920000⟩,⟨-208260000,-160380000⟩,⟨196362000,196608000⟩,⟨25254000,35994000⟩,⟨193275000,194985000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_046Parts (by decide +kernel)

private def r064_007_047Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩]⟩]

private theorem r064_007_047 : Block grid 64 7 47 48 113 :=
  single grid 64 7 47 113 ⟨1310720000,⟨1285460000,1294120000⟩,⟨-255760000,-208140000⟩,⟨196416000,196608000⟩,⟨27645000,38364000⟩,⟨192819000,194661000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_047Parts (by decide +kernel)

private def r064_007_048Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,56⟩,true,0⟩]⟩]

private theorem r064_007_048 : Block grid 64 7 48 49 112 :=
  single grid 64 7 48 112 ⟨1310720000,⟨1275180000,1285580000⟩,⟨-302900000,-255640000⟩,⟨196149000,196608000⟩,⟨30030000,40728000⟩,⟨192336000,194307000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_048Parts (by decide +kernel)

private def r064_007_049Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,56⟩,true,0⟩]⟩]

private theorem r064_007_049 : Block grid 64 7 49 50 111 :=
  single grid 64 7 49 111 ⟨1310720000,⟨1263180000,1275300000⟩,⟨-349640000,-302780000⟩,⟨195765000,196557000⟩,⟨32412000,43086000⟩,⟨191820000,193923000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_049Parts (by decide +kernel)

private def r064_007_050Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩]⟩]

private theorem r064_007_050 : Block grid 64 7 50 51 110 :=
  single grid 64 7 50 110 ⟨1310720000,⟨1249440000,1263300000⟩,⟨-395900000,-349520000⟩,⟨195264000,196380000⟩,⟨34791000,45435000⟩,⟨191277000,193512000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_050Parts (by decide +kernel)

private def r064_007_051Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩]⟩]

private theorem r064_007_051 : Block grid 64 7 51 52 110 :=
  single grid 64 7 51 110 ⟨1310720000,⟨1234040000,1249560000⟩,⟨-441620000,-395780000⟩,⟨194643000,196083000⟩,⟨37161000,47778000⟩,⟨190704000,193068000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_051Parts (by decide +kernel)

private def r064_007_052Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩]⟩]

private theorem r064_007_052 : Block grid 64 7 52 53 108 :=
  single grid 64 7 52 108 ⟨1310720000,⟨1216940000,1234160000⟩,⟨-486740000,-441500000⟩,⟨193905000,195669000⟩,⟨39528000,50115000⟩,⟨190104000,192600000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_052Parts (by decide +kernel)

private def r064_007_053Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩]⟩]

private theorem r064_007_053 : Block grid 64 7 53 54 107 :=
  single grid 64 7 53 107 ⟨1310720000,⟨1198200000,1217060000⟩,⟨-531200000,-486620000⟩,⟨193050000,195138000⟩,⟨41889000,52446000⟩,⟨189477000,192099000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_053Parts (by decide +kernel)

private def r064_007_054Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩]⟩]

private theorem r064_007_054 : Block grid 64 7 54 55 106 :=
  single grid 64 7 54 106 ⟨1310720000,⟨1177840000,1198320000⟩,⟨-574960000,-531080000⟩,⟨192081000,194487000⟩,⟨44244000,54768000⟩,⟨188817000,191571000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_054Parts (by decide +kernel)

private def r064_007_055Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩]⟩]

private theorem r064_007_055 : Block grid 64 7 55 56 104 :=
  single grid 64 7 55 104 ⟨1310720000,⟨1155880000,1177960000⟩,⟨-617920000,-574840000⟩,⟨190995000,193722000⟩,⟨46590000,57081000⟩,⟨188133000,191013000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_055Parts (by decide +kernel)

private def r064_007_056Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩]⟩]

private theorem r064_007_056 : Block grid 64 7 56 57 103 :=
  single grid 64 7 56 103 ⟨1310720000,⟨1132360000,1156000000⟩,⟨-660040000,-617800000⟩,⟨189795000,192837000⟩,⟨48930000,59385000⟩,⟨187416000,190428000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_056Parts (by decide +kernel)

private def r064_007_057Parts : List Piece :=
  [⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩]⟩]

private theorem r064_007_057 : Block grid 64 7 57 58 102 :=
  single grid 64 7 57 102 ⟨1310720000,⟨1107300000,1132480000⟩,⟨-701280000,-659920000⟩,⟨188478000,191838000⟩,⟨51264000,61680000⟩,⟨186675000,189813000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_057Parts (by decide +kernel)

private def r064_007_058Parts : List Piece :=
  [⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩]⟩]

private theorem r064_007_058 : Block grid 64 7 58 59 102 :=
  single grid 64 7 58 102 ⟨1310720000,⟨1080740000,1107420000⟩,⟨-741560000,-701160000⟩,⟨187050000,190722000⟩,⟨53589000,63966000⟩,⟨185904000,189168000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_058Parts (by decide +kernel)

private def r064_007_059Parts : List Piece :=
  [⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩]⟩]

private theorem r064_007_059 : Block grid 64 7 59 60 104 :=
  single grid 64 7 59 104 ⟨1310720000,⟨1052720000,1080860000⟩,⟨-780840000,-741440000⟩,⟨185508000,189495000⟩,⟨55905000,66243000⟩,⟨185106000,188496000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_059Parts (by decide +kernel)

private def r064_007_060Parts : List Piece :=
  [⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩]⟩]

private theorem r064_007_060 : Block grid 64 7 60 61 104 :=
  single grid 64 7 60 104 ⟨1310720000,⟨1023260000,1052840000⟩,⟨-819060000,-780720000⟩,⟨183855000,188151000⟩,⟨58215000,68508000⟩,⟨184278000,187797000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_060Parts (by decide +kernel)

private def r064_007_061Parts : List Piece :=
  [⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩]⟩]

private theorem r064_007_061 : Block grid 64 7 61 62 104 :=
  single grid 64 7 61 104 ⟨1310720000,⟨992420000,1023380000⟩,⟨-856180000,-818940000⟩,⟨182091000,186693000⟩,⟨60516000,70767000⟩,⟨183423000,187068000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_061Parts (by decide +kernel)

private def r064_007_062Parts : List Piece :=
  [⟨70320128,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩]⟩]

private theorem r064_007_062 : Block grid 64 7 62 63 104 :=
  single grid 64 7 62 104 ⟨1310720000,⟨960240000,992540000⟩,⟨-892120000,-856060000⟩,⟨180216000,185124000⟩,⟨62805000,73011000⟩,⟨182541000,186309000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_062Parts (by decide +kernel)

private def r064_007_063Parts : List Piece :=
  [⟨70320128,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨46,47⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩]⟩]

private theorem r064_007_063 : Block grid 64 7 63 64 103 :=
  single grid 64 7 63 103 ⟨1310720000,⟨926740000,960360000⟩,⟨-926860000,-892000000⟩,⟨178233000,183441000⟩,⟨65088000,75246000⟩,⟨181632000,185526000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_063Parts (by decide +kernel)

private theorem partA064W007R032_0_0 : Block grid 64 7 32 34 255 :=
  SexticBands.join (i:=32) (j:=33) (k:=34) (u:=128) (v:=127) r064_007_032 r064_007_033

private theorem partA064W007R032_0_1 : Block grid 64 7 34 36 255 :=
  SexticBands.join (i:=34) (j:=35) (k:=36) (u:=128) (v:=127) r064_007_034 r064_007_035

private theorem partA064W007R032_0_2 : Block grid 64 7 36 38 252 :=
  SexticBands.join (i:=36) (j:=37) (k:=38) (u:=126) (v:=126) r064_007_036 r064_007_037

private theorem partA064W007R032_0_3 : Block grid 64 7 38 40 246 :=
  SexticBands.join (i:=38) (j:=39) (k:=40) (u:=125) (v:=121) r064_007_038 r064_007_039

private theorem partA064W007R032_0_4 : Block grid 64 7 40 42 241 :=
  SexticBands.join (i:=40) (j:=41) (k:=42) (u:=121) (v:=120) r064_007_040 r064_007_041

private theorem partA064W007R032_0_5 : Block grid 64 7 42 44 236 :=
  SexticBands.join (i:=42) (j:=43) (k:=44) (u:=119) (v:=117) r064_007_042 r064_007_043

private theorem partA064W007R032_0_6 : Block grid 64 7 44 46 233 :=
  SexticBands.join (i:=44) (j:=45) (k:=46) (u:=117) (v:=116) r064_007_044 r064_007_045

private theorem partA064W007R032_0_7 : Block grid 64 7 46 48 226 :=
  SexticBands.join (i:=46) (j:=47) (k:=48) (u:=113) (v:=113) r064_007_046 r064_007_047

private theorem partA064W007R032_0_8 : Block grid 64 7 48 50 223 :=
  SexticBands.join (i:=48) (j:=49) (k:=50) (u:=112) (v:=111) r064_007_048 r064_007_049

private theorem partA064W007R032_0_9 : Block grid 64 7 50 52 220 :=
  SexticBands.join (i:=50) (j:=51) (k:=52) (u:=110) (v:=110) r064_007_050 r064_007_051

private theorem partA064W007R032_0_10 : Block grid 64 7 52 54 215 :=
  SexticBands.join (i:=52) (j:=53) (k:=54) (u:=108) (v:=107) r064_007_052 r064_007_053

private theorem partA064W007R032_0_11 : Block grid 64 7 54 56 210 :=
  SexticBands.join (i:=54) (j:=55) (k:=56) (u:=106) (v:=104) r064_007_054 r064_007_055

private theorem partA064W007R032_0_12 : Block grid 64 7 56 58 205 :=
  SexticBands.join (i:=56) (j:=57) (k:=58) (u:=103) (v:=102) r064_007_056 r064_007_057

private theorem partA064W007R032_0_13 : Block grid 64 7 58 60 206 :=
  SexticBands.join (i:=58) (j:=59) (k:=60) (u:=102) (v:=104) r064_007_058 r064_007_059

private theorem partA064W007R032_0_14 : Block grid 64 7 60 62 208 :=
  SexticBands.join (i:=60) (j:=61) (k:=62) (u:=104) (v:=104) r064_007_060 r064_007_061

private theorem partA064W007R032_0_15 : Block grid 64 7 62 64 207 :=
  SexticBands.join (i:=62) (j:=63) (k:=64) (u:=104) (v:=103) r064_007_062 r064_007_063

private theorem partA064W007R032_1_0 : Block grid 64 7 32 36 510 :=
  SexticBands.join (i:=32) (j:=34) (k:=36) (u:=255) (v:=255) partA064W007R032_0_0 partA064W007R032_0_1

private theorem partA064W007R032_1_1 : Block grid 64 7 36 40 498 :=
  SexticBands.join (i:=36) (j:=38) (k:=40) (u:=252) (v:=246) partA064W007R032_0_2 partA064W007R032_0_3

private theorem partA064W007R032_1_2 : Block grid 64 7 40 44 477 :=
  SexticBands.join (i:=40) (j:=42) (k:=44) (u:=241) (v:=236) partA064W007R032_0_4 partA064W007R032_0_5

private theorem partA064W007R032_1_3 : Block grid 64 7 44 48 459 :=
  SexticBands.join (i:=44) (j:=46) (k:=48) (u:=233) (v:=226) partA064W007R032_0_6 partA064W007R032_0_7

private theorem partA064W007R032_1_4 : Block grid 64 7 48 52 443 :=
  SexticBands.join (i:=48) (j:=50) (k:=52) (u:=223) (v:=220) partA064W007R032_0_8 partA064W007R032_0_9

private theorem partA064W007R032_1_5 : Block grid 64 7 52 56 425 :=
  SexticBands.join (i:=52) (j:=54) (k:=56) (u:=215) (v:=210) partA064W007R032_0_10 partA064W007R032_0_11

private theorem partA064W007R032_1_6 : Block grid 64 7 56 60 411 :=
  SexticBands.join (i:=56) (j:=58) (k:=60) (u:=205) (v:=206) partA064W007R032_0_12 partA064W007R032_0_13

private theorem partA064W007R032_1_7 : Block grid 64 7 60 64 415 :=
  SexticBands.join (i:=60) (j:=62) (k:=64) (u:=208) (v:=207) partA064W007R032_0_14 partA064W007R032_0_15

private theorem partA064W007R032_2_0 : Block grid 64 7 32 40 1008 :=
  SexticBands.join (i:=32) (j:=36) (k:=40) (u:=510) (v:=498) partA064W007R032_1_0 partA064W007R032_1_1

private theorem partA064W007R032_2_1 : Block grid 64 7 40 48 936 :=
  SexticBands.join (i:=40) (j:=44) (k:=48) (u:=477) (v:=459) partA064W007R032_1_2 partA064W007R032_1_3

private theorem partA064W007R032_2_2 : Block grid 64 7 48 56 868 :=
  SexticBands.join (i:=48) (j:=52) (k:=56) (u:=443) (v:=425) partA064W007R032_1_4 partA064W007R032_1_5

private theorem partA064W007R032_2_3 : Block grid 64 7 56 64 826 :=
  SexticBands.join (i:=56) (j:=60) (k:=64) (u:=411) (v:=415) partA064W007R032_1_6 partA064W007R032_1_7

private theorem partA064W007R032_3_0 : Block grid 64 7 32 48 1944 :=
  SexticBands.join (i:=32) (j:=40) (k:=48) (u:=1008) (v:=936) partA064W007R032_2_0 partA064W007R032_2_1

private theorem partA064W007R032_3_1 : Block grid 64 7 48 64 1694 :=
  SexticBands.join (i:=48) (j:=56) (k:=64) (u:=868) (v:=826) partA064W007R032_2_2 partA064W007R032_2_3

private theorem partA064W007R032_4_0 : Block grid 64 7 32 64 3638 :=
  SexticBands.join (i:=32) (j:=48) (k:=64) (u:=1944) (v:=1694) partA064W007R032_3_0 partA064W007R032_3_1

theorem blockA064W007R032 : Block grid 64 7 32 64 3638 := partA064W007R032_4_0

end EHP.Certificates.SexticBands.ThreeQuarters
