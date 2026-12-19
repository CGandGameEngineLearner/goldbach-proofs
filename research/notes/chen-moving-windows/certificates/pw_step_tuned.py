"""Verify a finely subdivided correction under the parent Chen certificate."""



def bands():
    starts=[360,371,372,374,375,376,377,378,379,380,381,382,383]
    values=[500,400,350,300,280,260,250,200,140,80,40,20]
    return list(zip(starts,starts[1:],values))


def split(data):
    segments=bands()
    e=data['edges']
    m=len(e)-2
    assert e[-2:]==[360,1000] and all(all(i<m for i in mark) and j<=m
                                       for mark,j,w in data['weights'])
    return dict(data,edges=e[:-1]+[b for a,b,w in segments]+[1000]),{m+i:w for i,(a,b,w) in enumerate(segments)}
