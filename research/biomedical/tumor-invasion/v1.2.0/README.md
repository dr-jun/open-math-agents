# 세포외기질 분해가 빨라질 때 종양 침윤파의 최소 속도

v1.2.0 · Colson 등, 식 (2.11), (3.16), §5

종양세포가 주변의 세포외기질(extracellular matrix, ECM)을 얼마나 빨리 분해하는지에 따라 침윤 전선의 최소 속도가 어떻게 달라지는지 묻는 모형이다. 파동 앞의 무차원 기질 밀도 $0<d<1$을 고정하고 분해율 $\kappa$를 키우면, 방정식이 허용하는 최소 진행파 속도 $c_*(\kappa,d)$는 **2로 수렴한다**. 2는 기질이 없는 같은 모형의 무차원 최소 속도다. 원문 §5는 이 구간의 속도 특성화를 미해결로 남겼다. [원문 §5](https://arxiv.org/html/2107.11106#S5) · [기질이 없는 모형과의 연결](https://arxiv.org/html/2107.11106#S2.Thmrem1)

증명은 수렴 속도에도 한쪽 경계를 준다. 임의의 $C>\pi^2$에 대해 충분히 큰 $\kappa$에서

$$0\le(2-c_*(\kappa,d))(\log\kappa)^2<C.$$

따라서 $d>0$이면 충분히 큰 분해율에서 최소 속도는 선형화가 주는 $2\sqrt{1-d}$를 엄격하게 넘는다. 정확한 선도계수, 모든 유한 분해율에서의 속도, 시간에 따라 초기 종양이 선택하는 속도는 남은 문제다. 이 결론은 $d=1$인 경계 조건을 다루지 않는다.

## 유한 분해율에서 쓰는 하한

종양세포 밀도 $n$이 $b$에서 $a$로 떨어지는 전선의 구간을 택한다. $0<a<b<1$, $R=\log(b/a)$이고

$$G=\frac{1-b}{1+\frac{d}{1-d}\exp(-\kappa a/4)},\qquad
c_*(\kappa,d)\ \ge\ 2\sqrt{\frac{G}{1+(\pi/R)^2}}.$$

예를 들어 $d=3/4$이면 원문 선형 하한은 1이다. 아래 값은 유한 속도의 **증명된 하한**을 내림한 것이다. 구간산술로 각 값의 마지막 자릿수를 검산했다.

| 분해율 κ | 종양세포 밀도 구간 [a,b] | 최소 속도 하한 |
|---|---|---|
| 1,024 | [1/64, 1/4] | 1.11585 |
| 16,384 | [1/256, 1/4] | 1.38205 |
| 1,000,000 | [1/20,000, 1/20] | 1.77445 |

## 증명

1. 원문 식 (2.11)에서 $p=n'$이고 $(p+cn)'=-(1-n)n(1-m)<0$이다. 앞쪽에서 $p+cn\to0$이므로 $0<-p/n\le c$이다. 기질 밀도 $m$에 대해 $[m/(1-m)]\exp(\kappa n/c^2)$를 미분하면 그 값에 $(\kappa/c^2)(p+cn)$를 곱한 값이 된다. 따라서 전선 어디서나 이 양은 앞쪽 극한 $d/(1-d)$ 이하이다. 이는 원문 식 (3.16)의 적분을 현재 지점의 종양세포 밀도로 제어한다. [원문 식 (3.16)](https://arxiv.org/html/2107.11106#S3.E16)
2. $c\le2$이면 $a\le n\le b$에서 $g=(1-n)(1-m)\ge G$이다. $z=-p/n$은 $z'=z^2-cz+g$를 만족한다. $w^2=G-c^2/4>0$인 경우 $P(z)=\frac12\log((z-c/2)^2+w^2)+\frac c{2w}\arctan((z-c/2)/w)$로 둔다. $P'(z)=z/((z-c/2)^2+w^2)$이므로 $P(z)+\log n$은 그 구간에서 증가한다. $0\le z\le c$와 $P(c)-P(0)<c\pi/(2w)$로부터 $R<c\pi/(2w)$이다. 양변을 제곱해 정리하면 위 속도 하한을 얻는다. $w^2\le0$ 또는 $c>2$이면 하한은 바로 성립한다. 모든 허용 속도에 대해 성립하므로 하한은 그 하한값(infimum)에도 성립한다.
3. 속도 2의 파동 존재는 원문 보조정리 3.12에서 따른다. Lean에서는 MattGaiser의 공개된 파동 구성 정리에 $H(t)=1-\exp(-2t)$를 넣어 직접 검증했다. 따라서 $c_*\le2$이다. [원문 보조정리 3.12](https://arxiv.org/html/2107.11106#S3.Thmthm12) · [선행 구성 증명](https://github.com/lefttosolve2/open-math-agents/pull/187396/files)
4. $x=\log\kappa$로 두고 충분히 큰 $x$에서 $b=x^{-3}$, $a=4x e^{-x}$를 고른다. 그러면 $R=x-4\log x-\log4$, $R/x\to1$, $\exp(-\kappa a/4)=e^{-x}$이다. $S=G/(1+(\pi/R)^2)$에서 $S\to1$, $x^2(1-S)\to\pi^2$이다. $2-2\sqrt{S}=2(1-S)/(1+\sqrt S)$를 쓰면 위의 한쪽 오차 경계와 극한이 나온다.

## 검증과 제출 범위

FastDegradation.lean은 공식 명제의 waveSpeeds 정의에서 유한 속도 하한을 유도한다. SpeedLimit.lean은 같은 minimalSpeed 정의에서 극한과 로그 제곱 경계를 증명한다. 새 정리 7개의 Lean 커널 공리는 propext, Classical.choice, Quot.sound뿐이다. 원본 등록 명제 파일에는 심사 형식상 미증명 선언 하나가 있다. 새 증명은 그 선언을 공리로 사용하지 않는다. 신규 두 모듈은 모든 경고를 오류로 처리했다. 원본 그대로 담은 선행 파일에는 Lean 스타일 경고가 있다.

기존 공식 PR #187396은 MattGaiser가 제출한 두 모수에 대한 단조성 증명으로, 이 점검 시점에 미병합이었다. 첨부된 vendor/WaveConstruction.lean은 해당 PR의 실제 파일(54bf440d)의 복사본이다. 선행 증명과 v1.1.0의 낮은 분해율 결과는 이번 직접 풀이 건수에서 제외했다. [등록 명제](https://github.com/lefttosolve2/open-math-agents/blob/a42066ee9edd58a2a604642a3bb5a9621d46a898/statements/arxiv-2107.11106.lean) · [MattGaiser의 원본 파일](https://github.com/lefttosolve2/open-math-agents/blob/b206011e8537d372ffdb78f02ce97fdf7a593ef6/proofs/arxiv-2107.11106.lean)

재현에는 formal-conjectures 커밋 9097e2f90e66의 Mathlib 환경, open-math-agents의 lint.py와 catalog.json, Python의 mpmath가 필요하다. verify.sh가 공식 명제 및 선행 파일의 Git 해시를 대조하고, 린트, 새 증명 컴파일, 공리 감사, 구간산술을 순서대로 실행한다.

```sh
sh verify.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents
```
