// Exact small cones. Counts are of surviving labelings, not isomorphism classes.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <gmpxx.h>
using namespace std;
constexpr long scale=1000000;
int n, g[11][11], d[11];
long countAll, easy, middle;
long w[101];
mpz_class M[11][11];

void verify(){
    ++countAll;
    for(int i=0;i<=n;i++){
        d[i]=0;
        for(int j=0;j<=n;j++)d[i]+=g[i][j];
    }
    long lower=-1414214;
    for(int i=0;i<=n;i++)
        for(int j=0;j<i;j++)if(g[i][j])lower+=w[d[i]*d[j]];
    if(lower>=0 && 2*lower>=(n-2)*scale){++easy;return;}
    // Any base regular of degree N/2-1 has R = N/2-1 + sqrt(2).
    if(n%2==0 && all_of(d,d+n,[](int k){return 2*k==n;})){++middle;return;}
    // Pivot on the apex last. Positive leading minors through size n
    // suffice, but allow one negative pivot anywhere by inertia.
    for(int i=0;i<=n;i++)
        for(int j=i;j<=n;j++)M[i][j]=(i==j?lower:-scale*g[i][j]);
    mpz_class prev=1;
    int neg=0;
    for(int i=0;i<=n;i++){
        mpz_class pivot=M[i][i];
        if(!sgn(pivot)||neg>1){
            printf("Check failed at N=%d, lower=%ld\n",n,lower);
            exit(1);
        }
        neg+=(sgn(pivot)!=sgn(prev));
        for(int j=i+1;j<=n;j++)for(int k=j;k<=n;k++){
            M[j][k]=pivot*M[j][k]-M[i][j]*M[i][k];
            mpz_divexact(M[j][k].get_mpz_t(),M[j][k].get_mpz_t(),prev.get_mpz_t());
        }
        prev=pivot;
    }
    if(neg>1){printf("Two negative pivots, N=%d\n",n);exit(1);}
}
// At equality of preceding prefixes, refuse a lex loss to a transposition.
bool valid(int row){
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        for(int k=0;k<n;k++)if(k!=i && k!=j){
            if(min(k,j)>row)break;
            if(g[i][k]!=g[j][k]){
                if(g[i][k]<g[j][k])return false;
                break;
            }
        }
    }
    return true;
}
void search(int i){
    if(i==n-1){verify();return;}
    for(int mask=0;mask<(1<<(n-i-1));mask++){
        for(int j=i+1;j<n;j++)g[i][j]=g[j][i]=(mask>>(j-i-1))&1;
        if(valid(i))search(i+1);
    }
}
int main(){
    for(int k=1;k<=100;k++){
        long l=0,r=scale+1;
        while(r-l>1){
            long m=(l+r)/2;
            if(k*m*m<=scale*scale)l=m;else r=m;
        }
        w[k]=l;
    }
    for(n=1;n<=9;n++){
        for(auto &row:g)fill(row,row+11,0);
        for(int i=0;i<n;i++)g[i][n]=g[n][i]=1;
        countAll=easy=middle=0;
        search(0);
        printf("%d %ld %ld %ld %ld\n",n,countAll,easy,middle,countAll-easy-middle);
        fflush(stdout);
    }
}
