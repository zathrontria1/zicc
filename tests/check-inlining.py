"""Same-TU policy, sequencing, storage, control-flow and linkage checks."""
import os
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
OUT=Path(os.environ.get('ZICC_LOGS_DIR', 'logs')).resolve() / 'inlining-check'
spec=importlib.util.spec_from_file_location('body',ROOT/'tests/check-body-codegen.py')
b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
c=b.c

KERNEL=r'''
#ifdef __ZICC__
#define FORCE __forceinline
#define NEVER __attribute__((noinline))
#define HINT inline
#define GCCFORCE __attribute__((always_inline))
#define ALIASNEVER __noinline
#else
#define FORCE
#define NEVER
#define HINT __inline
#define GCCFORCE
#define ALIASNEVER
#endif
volatile int events;
int plain(int a,int b){return a+b;}
static HINT int hinted(int x){x+=1;x+=2;x+=3;x+=4;x+=5;x+=6;x+=7;x+=8;x+=9;return x;}
static int larger(int x){x+=1;x+=2;x+=3;x+=4;x+=5;x+=6;x+=7;x+=8;x+=9;return x;}
NEVER int blocked(int x);
int blocked(int x){return x+7;}
NEVER int next(void){events++;return events;}
unsigned checked_byte_total;
void guarded_byte_update(unsigned char a,unsigned char b){
    if(a!=b&&b!=(unsigned char)(a+1))next();
    else if(a==b&&(unsigned char)(a+2)!=0)next();
    checked_byte_total+=a;
}
NEVER unsigned loop_guarded_update(unsigned char start,unsigned times){
    unsigned i;
    checked_byte_total=0;
    for(i=0;i<times;++i){
        unsigned char a=(unsigned char)(start+i);
        guarded_byte_update(a,(unsigned char)(a+(i!=1)));
    }
    return checked_byte_total;
}
FORCE int pair(int a,int z){return a*10+z;}
FORCE int tick(int n){events++;return n;}
FORCE int early(int n){int i,j,total=0;if(n<0)return -7;
 for(i=0;i<n;i++){if(i==2)continue;for(j=0;j<3;j++){if(j==1)break;total++;if(total==5)return total+10;}}
 return total;}
FORCE int local_array(int n){int a[3];a[0]=n;a[1]=n+1;a[2]=n+2;return a[0]+a[1]+a[2];}
FORCE unsigned long wide(unsigned long n,unsigned k){return (n<<k)+3ul;}
FORCE int aliased(int *p,int n){*p+=n;return *p;}
FORCE int via(int *p){return (*p)++;}
FORCE void bump(int *p){(*p)++;if(*p==3)return;(*p)++;}
FORCE int return_step(int n){int i;for(i=0;i<4;events++){if(i==n)return events;i++;}return 19;}
FORCE int far_read(const char * __far p){return p[1];}
int left_array[2],right_array[2],*destination_pointer;
FORCE int change_destination(void){destination_pointer=right_array;return 42;}
FORCE unsigned long change_wide(unsigned long *p){*p=99ul;return 2ul;}
struct Copy{int x,y;};struct Copy copy_a,copy_b,copy_c,*copy_target;
static FORCE struct Copy updated_copy(struct Copy value)
{
    value.x += 3;
    return value;
}
NEVER int check_aggregate_result(int value)
{
    struct Copy source = {value, value + 11};
    struct Copy updated = updated_copy(source);

    return source.x + updated.x + updated.y;
}
union Overlay {struct Copy low;struct {int skip;struct Copy value;} high;} overlay;
void copy_parameter(struct Copy value){copy_a=value;}
void copy_into_overlay(struct Copy value){overlay.high.value=value;}
FORCE void copy_into_overlay_forced(struct Copy value){overlay.high.value=value;}
NEVER void forward_parameter(int seed){struct Copy local={seed,seed+11};copy_parameter(local);}
NEVER void copy_overlap(void){copy_into_overlay(overlay.low);}
NEVER void copy_overlap_forced(void){copy_into_overlay_forced(overlay.low);}
struct Projection {unsigned char tag,values[32];};
int project(struct Projection a,struct Projection b){
    if(a.tag!=b.tag)return -7;
    return a.values[0]+b.values[31];
}
int project_mutating(struct Projection a,struct Projection b){
    a.values[0]+=3;
    return a.values[0]+b.values[0];
}
int project_identity(struct Projection a,struct Projection b){return a.values==b.values;}
NEVER int project_same(unsigned char first,unsigned char last){
    struct Projection a={0};
    a.values[0]=first;a.values[31]=last;
    return project(a,a);
}
NEVER int project_distinct(unsigned char first,unsigned char last,int different){
    struct Projection a={0},b={0};
    a.values[0]=first;b.values[31]=last;b.tag=different;
    return project(a,b);
}
NEVER int project_copy_observed(unsigned char first){
    struct Projection a={0};
    a.values[0]=first;
    return project_mutating(a,a)+project_identity(a,a)+a.values[0];
}
unsigned projected_words[2];
volatile unsigned observed_word;
int fixed_load(void){
    unsigned word,count;
    word=projected_words[1];
    count=word>>8;
    return count;
}
int changed_after_load(unsigned changed){
    unsigned word;
    word=projected_words[1];
    projected_words[1]=changed;
    return word>>8;
}
int observe_load(void){unsigned word;word=observed_word;return word>>8;}
NEVER int check_fixed_load(void){return fixed_load()==0x93;}
NEVER int check_changed_load(void){return changed_after_load(0xcd00)==0x93;}
NEVER int check_observe_load(void){return observe_load()==0xab;}
struct InlineField {unsigned preserved:12;unsigned updated:4;};
struct InlineField inline_field;
unsigned old_field;
int field_guard(unsigned value){
    old_field=inline_field.updated;
    inline_field.updated=value;
    if(value)return 1;
    return 2;
}
NEVER int fixed_field_guard(void){return field_guard(3U);}
NEVER int runtime_field_guard(unsigned value){return field_guard(value);}
struct LocalFields {unsigned low:1;unsigned middle:2;unsigned high:3;};
unsigned local_field_result;
NEVER void record_local_field(unsigned value){local_field_result=value;}
void local_field_update(int a,int b,int c){
    struct LocalFields fields={a,b,c},*ptr=&fields;
    ptr->high+=fields.middle-fields.low;
    record_local_field(ptr->high);
}
NEVER void fixed_local_fields(void){local_field_update(1,2,3);}
NEVER void runtime_local_fields(int value){local_field_update(1,2,value);}
int indexed_inline_slots[4];
int indexed_inline_pos,indexed_inline_value;
int inline_store_value(int value){return indexed_inline_value+=value;}
NEVER int check_inline_index(int value){
    indexed_inline_pos=1;
    indexed_inline_value=4;
    indexed_inline_slots[0]=8;
    indexed_inline_slots[1]=9;
    indexed_inline_slots[indexed_inline_pos++]=inline_store_value(value);
    return indexed_inline_pos==2&&indexed_inline_value==4+value&&
        indexed_inline_slots[0]==8&&indexed_inline_slots[1]==4+value;
}
int unused_guard,discarded_guard_store;
volatile int volatile_guard;
volatile int literal_guard_state;
int literal_guard(void){
    if(++literal_guard_state>1)return -3;
    return 7;
}
NEVER int conditional_literal_guard(int enabled){return enabled?literal_guard():19;}
FORCE int discarded_pure_guard(void){
    discarded_guard_store=1;
    if(unused_guard<=0)return 1;
    else return 0;
}
FORCE int discarded_effectful_guard(void){
    if(volatile_guard&&next())return 1;
    else return 0;
}
NEVER int check_discarded_guards(int value){
    discarded_guard_store=0;events=0;volatile_guard=value;
    discarded_pure_guard();
    discarded_effectful_guard();
    return discarded_guard_store==1&&events==(value!=0);
}
NEVER int check_field_guard(int n){
    fixed_local_fields();
    if(local_field_result!=4)return 0;
    runtime_local_fields(n);
    if(local_field_result!=n+1)return 0;
    inline_field.preserved=0xaceU;inline_field.updated=12;
    if(fixed_field_guard()!=1||old_field!=12||inline_field.updated!=3||
       inline_field.preserved!=0xaceU)return 0;
    return runtime_field_guard(n)==(n?1:2)&&old_field==3&&
        inline_field.updated==n&&inline_field.preserved==0xaceU;
}
unsigned char wrapper_log[8];
unsigned wrapper_count;
NEVER void record_wrapper_pair(unsigned a,unsigned b){
    wrapper_log[wrapper_count++]=a;
    wrapper_log[wrapper_count++]=b;
}
int two_calls(int value){
    unsigned char a=value,b=value+1;
    record_wrapper_pair(a,b);
    a^=b;b^=a;a^=b;
    record_wrapper_pair(a,b);
    return 0;
}
NEVER int check_loop_wrapper(int start,unsigned times){
    unsigned i;
    wrapper_count=0;
    for(i=0;i<times;++i)two_calls(start+i);
    return wrapper_count==8&&wrapper_log[0]==255&&wrapper_log[1]==0&&
        wrapper_log[2]==0&&wrapper_log[3]==255&&wrapper_log[4]==0&&
        wrapper_log[5]==1&&wrapper_log[6]==1&&wrapper_log[7]==0;
}
FORCE struct Copy *copy_destination(void){events++;return copy_target;}
FORCE struct Copy *copy_source(void){events++;copy_target=&copy_b;return &copy_a;}
FORCE int copy_value(struct Copy *a,struct Copy *b){return (*a=*b).y;}
FORCE int local_struct(int n){struct Copy a,b;a.x=n;a.y=n+1;b=a;return b.x+b.y;}
FORCE int recursive_leaf(int x){return x+1;}
GCCFORCE int forced_attribute(int x){return x+9;}
ALIASNEVER int blocked_alias(int x){return x+11;}
NEVER int pressure_case(int x){volatile int a=x,b=x,c=x,d=x,e=x,f=x,g=x,h=x,i=x,j=x,k=x,l=x,m=x,n=x,o=x,p=x;
 return plain(x,3)+a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p;}
NEVER int recursive(int n){if(n==0)return 1;return recursive(n-1)+recursive_leaf(n);}
NEVER int automatic_case(int x){return plain(x,3);}
NEVER int hinted_case(int x){return hinted(x);}
static HINT int shared_leaf(int x){return x+6;}
static int retained_wide_caller(long long x){return shared_leaf((int)x);}
NEVER int shared_leaf_case(int x){return shared_leaf(x);}
NEVER int larger_case(int x){return larger(x);}
NEVER int blocked_case(int x){return blocked(x);}
NEVER void action_true(void){events=17;}
NEVER void action_false(void){events=-19;}
void choose_action(int value,int expected){
 if(value==expected)action_true();else action_false();}
NEVER void check_action(int value){choose_action(value,5);}
int guard_state;
volatile int guard_checks;
int next_guard(void){++guard_checks;guard_state=!guard_state;return guard_state;}
void guarded_loop(int enabled,int after){
 if(enabled){action_true();action_true();}
 while(next_guard()){
  if(enabled){enabled=after;break;}
 }
 if(enabled)action_false();
}
NEVER void fixed_guard_loop(void){guarded_loop(0,1);}
NEVER void runtime_guard_loop(int enabled){guarded_loop(enabled,1);}
int read_selected_word(const long *raw){
 const int *word=(const int *)raw;
 return word[3];
}
int selected_word(const int *src){
 const int *selected;
 int fallback[32];
 if(src!=0) selected=src;
 else {fallback[3]=events;selected=fallback;}
 return read_selected_word((const long *)selected);
}
NEVER int fixed_null_guard(void){return selected_word((const int *)(void *)0);}
volatile long observed_long;
FORCE void save_long_low(long value){events=(int)value;}
FORCE void save_long_full(long value){observed_long=value;}
NEVER void call_long_low(int value){save_long_low((long)(value+events));}
NEVER void call_long_full(int value){save_long_full((long)(value+events));}
int early_auto(int x){if(x<0)return 0;events=x;return 1;}
NEVER int early_auto_case(int x){return early_auto(x);}
int later(int);
NEVER int forward_case(int x){return later(x);}
int later(int x){return x+13;}
FORCE unsigned char narrow(unsigned char x){x++;return x;}
static int state;
static FORCE unsigned char matches_state(int value){if(value==state)return 1;return 0;}
NEVER int state_guard(int value){if(matches_state(value)&&next())return 1;return 0;}
unsigned short state_left,state_right;
static unsigned short read_left(void){return state_left;}
static unsigned short read_right(void){return state_right;}
static char same_state(void){if(read_left()==read_right())return 1;else return 0;}
NEVER int state_branch(void){if(!same_state()&&next())return 7;return 2;}
int bins[4]={2,3,5,7},totals[2];
int add_elements(int *a,int *b){return *a+*b;}
int selected_bin;
int sum_from(int start){
 int i,j=start,k=selected_bin;
 totals[k]=bins[j];++j;
 for(i=j;i<4;++i){totals[k]=add_elements(&totals[k],&bins[j]);++j;}
 return totals[k];}
NEVER int fixed_sum(void){return sum_from(0);}
NEVER int runtime_sum(int start){return sum_from(start);}
NEVER int indexed_sum(int start,int end,int k){
 int j;for(j=start;j<end;++j)totals[k]=add_elements(&totals[k],&bins[j]);
 return totals[k];}
NEVER int indexed_step(int j){int sum=add_elements(&bins[j++],&bins[0]);return sum+j;}
NEVER int indexed_volatile(volatile int j){return add_elements(&bins[j],&bins[0]);}
int public_arith_leaf(int a,int b){return ((a^b)+5)-(a>>2);}
NEVER int pressure_loop_leaf(int n){
 int i,a=1,b=2,c=3,d=4,e=5,f=6,g=7,h=8,k=9,m=10,p=11,q=12,acc=0;
 for(i=0;i<n;++i){acc+=public_arith_leaf(a+i,b-i);a+=3;b+=5;c^=a;d^=b;e+=c;f+=d;g^=e;h+=f;k^=g;m+=h;p^=k;q+=m;}
 return acc+c+d+e+f+g+h+k+m+p+q;}
static signed char scale_signed_leaf(int x,int z){return (signed char)((x+z*4)>>4);}
static int scale_signed_int_leaf(int x,int z){return (x+z*4)>>4;}
static int take_schar_leaf(signed char x,int k){return (int)x*3+k;}
unsigned char leaf_bytes[4];
NEVER int signed_leaf_cases(const int *in){
 int i,sum=0;
 for(i=0;i<4;++i){
  int s=(int)scale_signed_leaf(in[i],i-2);
  leaf_bytes[i]=(unsigned char)(124+scale_signed_int_leaf(in[i],i-2));
  sum+=s+take_schar_leaf(in[i],i);
 }
 return sum;}
NEVER unsigned char signed_byte_store_leaf(const int *in){
 int i;
 for(i=0;i<4;++i)leaf_bytes[i]=(unsigned char)(124+scale_signed_int_leaf(in[i],i-2));
 return leaf_bytes[0];}
static int leaf_once(int a){return (a<<1)+3;}
static int leaf_twice(int a){return a*a+a;}
static int leaf_pair(int a,int b){return (a<<2)-b;}
static int scalar_leaf(int value)
{
    return (value ^ 7) + 5;
}
NEVER int scalar_caller(int value)
{
    return scalar_leaf(value);
}
int external_record(int value, int key);
static FORCE int call_external(int value)
{
    return external_record(value, 13);
}
NEVER int external_caller(int value)
{
    return call_external(value) + 1;
}
int read_inline_slot(void);
int *inlined_slot;
static FORCE int stack_wrapper(int value)
{
    int local = value;

    inlined_slot = &local;
    return read_inline_slot();
}
NEVER int stack_caller(int value)
{
    return stack_wrapper(value);
}
int write_outputs(int *first, int *second)
{
    *first = 11;
    *second = 13;
    return 7;
}
NEVER int aliased_outputs(int value)
{
    int result = write_outputs(&value, &value);

    return result + value;
}
int adjust_output(int *value)
{
    if (*value > 8) {
        *value -= 7;
    } else {
        *value += 3;
    }

    return *value;
}
NEVER int guarded_direct_output(int input)
{
    int value = input;
    int result = adjust_output(&value);

    return result + value;
}
NEVER int effectful_leaf_cases(volatile int *vp,int x,int y){
 int r=0;
 r+=leaf_once(next());
 r+=leaf_once(x++);
 r+=leaf_twice(next());
 r+=leaf_twice(*vp);
 r+=leaf_pair(x++,y++);
 leaf_bytes[x&3]=(unsigned char)leaf_once(y++);
 return r+x+y+leaf_bytes[0]+leaf_bytes[1]+leaf_bytes[2]+leaf_bytes[3];}
struct Transfer;
struct TransferLink {struct TransferLink *next;struct Transfer *owner;};
struct Transfer {struct TransferLink *head;long low,high;};
struct Transfer left_transfer,right_transfer;
struct TransferLink transfer_links[2];
void transfer_fields(struct Transfer *to,struct Transfer *from){
 if(!to->head){
  struct TransferLink *link=to->head=from->head;
  from->head=0;
  for(;link;link=link->next)link->owner=to;
 }
 if(to->low==-1){
  to->low=from->low;to->high=from->high;
  from->low=-1;from->high=0;
 }
}
NEVER int fixed_structure_transfer(int n){
 transfer_links[0].next=&transfer_links[1];transfer_links[1].next=0;
 transfer_links[0].owner=0;transfer_links[1].owner=0;
 left_transfer.head=0;right_transfer.head=transfer_links;
 left_transfer.low=-1;right_transfer.low=n;right_transfer.high=n+8192L;
 transfer_fields(&left_transfer,&right_transfer);
 return left_transfer.head==transfer_links&&right_transfer.head==0&&
  transfer_links[0].owner==&left_transfer&&transfer_links[1].owner==&left_transfer&&
  left_transfer.low==n&&left_transfer.high==n+8192L&&right_transfer.low==-1&&right_transfer.high==0;
}
NEVER int test_suite(int n){int i,j,sum,x,got;
 if(automatic_case(n)!=n+3||hinted_case(n)!=n+45||larger_case(n)!=n+45||blocked_case(n)!=n+7)return 1;
 if(early(-1)!=-7||early(4)!=3||early(10)!=15||local_array(n)!=n*3+3)return 2;
 if(wide(0x12345678ul,4)!=0x23456783ul)return 3;
 events=0;got=pair(next(),next());if(events!=2||(got!=12&&got!=21))return 4;
 events=0;if(0&&tick(1))return 5;if(!(1||tick(0)))return 6;if(events!=0)return 7;
 events=0;got=n?tick(11):tick(17);if(got!=(n?11:17)||events!=1)return 8;
 events=0;i=0;while(tick(i<4)){i++;if(i==2)continue;}if(i!=4||events!=5)return 9;
 events=0;sum=0;for(i=0;tick(i<4);i=tick(i+1)){if(i==1)continue;sum+=i;if(i==3)break;}
 if(sum!=5||events!=7)return 10;
 events=0;i=0;do{i++;if(i==2)continue;}while(tick(i<4));if(i!=4||events!=4)return 11;
 x=5;if(aliased(&x,x)!=10||x!=10)return 12;
 x=5;got=aliased(&x,2)+x;if((got!=12&&got!=14)||x!=7)return 13;
 x=0;j=1;(&x)[via(&x)]=pair(1,j);if(x!=11)return 14;
 if(recursive(3)!=10)return 15;
 if(shared_leaf_case(n)!=n+6)return 30;
 if(forced_attribute(n)!=n+9||blocked_alias(n)!=n+11||pressure_case(n)!=17*n+3)return 16;
 x=0;bump(&x);if(x!=2)return 17;bump(&x);if(x!=3)return 18;
 events=0;if(return_step(1)!=1||events!=1||far_read("AZ")!=90)return 19;
 destination_pointer=left_array;left_array[0]=10;right_array[0]=20;destination_pointer[0]=change_destination();
#ifdef __ZICC__
 if(left_array[0]!=42||right_array[0]!=20)return 20;
#else
 if(!((left_array[0]==42&&right_array[0]==20)||(left_array[0]==10&&right_array[0]==42)))return 20;
#endif
 {unsigned long value=5;value+=change_wide(&value);
  if(value!=101)return 21;
 }
 copy_a.x=7;copy_a.y=11;copy_b.x=19;copy_b.y=23;copy_c.x=0;copy_target=&copy_c;events=0;
 *copy_destination()=*copy_source();if(events!=2)return 22;
#ifdef __ZICC__
 if(copy_c.x!=7||copy_c.y!=11||copy_b.x!=19)return 23;
#endif
 copy_b.x=19;copy_b.y=23;
 if(copy_value(&copy_c,&copy_b)!=23||copy_c.x!=19||local_struct(n)!=2*n+1)return 24;
 if(forward_case(n)!=n+13||narrow((unsigned char)(n+253))!=((n+254)&255))return 25;
 events=0;if(early_auto_case(n)!=1||events!=n||early_auto_case(-1)!=0)return 26;
 state=5;events=0;if(state_guard(4)||events||!state_guard(5)||events!=1)return 27;
 state=4;if(state_guard(5)||events!=1||!state_guard(4)||events!=2)return 28;
 totals[1]=11;if(indexed_sum(1,4,1)!=26||indexed_sum(3,2,1)!=26||totals[0]!=0)return 31;
 if(indexed_step(1)!=7||indexed_volatile(2)!=7)return 32;
 selected_bin=n!=0;bins[0]=n+1;
 if(fixed_sum()!=n+16||totals[selected_bin]!=n+16)return 33;
 if(runtime_sum(n?2:1)!=(n?12:15))return 34;
 bins[0]=2;
 forward_parameter(n);
 if(copy_a.x!=n||copy_a.y!=n+11)return 35;
 overlay.low.x=n+9;overlay.low.y=n-13;copy_overlap();
 if(overlay.high.value.x!=n+9||overlay.high.value.y!=n-13)return 36;
 overlay.low.x=n-3;overlay.low.y=n+8;copy_overlap_forced();
 if(overlay.high.value.x!=n-3||overlay.high.value.y!=n+8)return 56;
 if(project_same(n,11)!=n+11||project_distinct(n,19,0)!=n+19||
    project_distinct(n,19,1)!=-7||project_copy_observed(n)!=3*n+3)return 43;
 projected_words[1]=0x9321;observed_word=0xab12;
 if(!check_fixed_load()||!check_changed_load()||projected_words[1]!=0xcd00||
    check_fixed_load()||!check_observe_load())return 44;
 if(!check_field_guard(n))return 45;
 if(!check_inline_index(n))return 46;
 if(!check_loop_wrapper(255,2))return 46;
 check_action(n);if(events!=-19)return 37;
 check_action(5);if(events!=17)return 38;
 state_left=n;state_right=n;events=0;
 if(state_branch()!=2||events!=0)return 39;
 state_right=n+1;
 if(state_branch()!=7||events!=1)return 40;
 guard_state=guard_checks=events=0;
 fixed_guard_loop();if(guard_state||guard_checks!=2||events)return 41;
 guard_checks=0;
 runtime_guard_loop(n);if(guard_state!=(n!=0)||guard_checks!=(n?1:2)||events!=(n?-19:0))return 42;
 events=1234;
 if(fixed_null_guard()!=1234)return 47;
 events=23;call_long_low(-724);if(events!=-701)return 48;
 events=23;call_long_full(-724);if(observed_long!=-701L)return 49;
 if(!check_discarded_guards(n))return 50;
 if(!fixed_structure_transfer(n))return 51;
 events=0;if(loop_guarded_update(255,3)!=256||events!=1)return 52;
 {
  const int signed_inputs[4]={200,-200,327,-195};
  volatile int vseed=5;
  int r1=pressure_loop_leaf(n+1);
  int r2=signed_leaf_cases(signed_inputs);
  int r3;
  events=4;
  r3=effectful_leaf_cases(&vseed,3,7);
  if(r2!=409)return 53;
  if(r3!=528||events!=6)return 54;
  if(signed_byte_store_leaf(signed_inputs)!=136)return 55;
  events^=r1^r2^r3;
 }
 return 0;}
'''

# Each source call has two local initializers, but its substituted value is
# one XOR expression. Repeated calls exercise the caller's growth budget
KERNEL += '''
unsigned mask_word(unsigned x){
 unsigned sign=0x8000, tag=0x1234;
 return (x^sign)^tag;
}
unsigned repeat_mask(unsigned x){
''' + ' x=mask_word(x);\n'*11 + ' return x;\n}\n'

SEMANTICS_DRIVER='''int test_suite(int);
unsigned repeat_mask(unsigned);
int selected_word(const int *);
int scalar_caller(int);
int external_caller(int);
int stack_caller(int);
int check_aggregate_result(int);
int aliased_outputs(int);
int guarded_direct_output(int);
int literal_guard(void), conditional_literal_guard(int);
extern volatile int literal_guard_state;
extern int *inlined_slot;
int external_record(int value, int key)
{
    return (value * 3) ^ key;
}
int read_inline_slot(void)
{
    volatile int scratch = 9;

    return *inlined_slot + scratch;
}
int main(void){
 int input[4]={3,5,7,42};
 if(test_suite(3)||test_suite(0))return 1;
 if(repeat_mask(0x4321)!=0xd115)return 5;
 if(scalar_caller(8)!=20)return 6;
 if(external_caller(6)!=32)return 7;
 if(stack_caller(33)!=42)return 8;
 if(check_aggregate_result(5)!=29)return 9;
 if(aliased_outputs(123)!=20)return 10;
 if(guarded_direct_output(2)!=10||guarded_direct_output(13)!=12)return 11;
    if(conditional_literal_guard(0)!=19||literal_guard_state!=0)return 2;
    if(conditional_literal_guard(1)!=7||literal_guard_state!=1)return 3;
    if(literal_guard()!=-3||literal_guard_state!=2)return 4;
 return selected_word(input)!=42;
}'''

def transfers_to(assembly,callee):
    return re.search(r'^    (?:jsr|jmp) \.loword\(' + re.escape(callee) + r'\)$',
                     assembly,re.M) is not None


def build(name,kernel,driver,flags=()):
    directory=OUT/name;directory.mkdir(parents=True,exist_ok=True);c.OUT=directory
    path=directory/'kernels.c';path.write_text(kernel)
    asm=path.with_suffix('.s');obj=path.with_suffix('.o')
    c.run([ROOT/'build/zicc.exe',path,'-o',asm,*flags])
    c.run([c.CC65/'ca65.exe','--cpu','65816','-g','-o',obj,asm])
    workspace=directory/'workspace.s';workspace.write_text('.exportzp __arith_lhs,__arith_rhs\n.segment "DP_SCRATCH": zeropage\n__arith_lhs:.res 4\n__arith_rhs:.res 28\n')
    c.run([c.CC65/'ca65.exe','-o',workspace.with_suffix('.o'),workspace])
    _,rom,sy=c.compile_case('driver',driver,extra_objects=[obj,workspace.with_suffix('.o'),ROOT/'build/integers.o',ROOT/'build/libc.a'],flags=list(flags))
    digest=b.run(directory,rom,sy)
    return asm.read_text(),digest


def build_allocated(name, kernel, driver, stage, flags=()):
    directory = OUT / name
    directory.mkdir(exist_ok=True)
    sources = ((directory / 'kernels.c', kernel), (directory / 'driver.c', driver))
    raw = directory / 'program.raw'
    rom = raw.with_suffix('.sfc')

    for path, contents in sources:
        path.write_text(contents)

    c.run([sys.executable, ROOT / 'tools/build-rom.py', *(path for path, _ in sources),
           '--stage', str(stage), '-o', raw, *flags])
    c.run([ROOT / 'build/romtool.exe', raw, rom, ROOT / 'tests/title.txt'])
    labels = {name.removeprefix('_'): int(addr, 16) for addr, name in
              re.findall(r'^al (\w+) \.(\S+)$', raw.with_suffix('.labels').read_text(), re.M)}
    return directory, b.run(directory, rom, labels)


def check_ir_inlining_assembly(assembly, automatic):
    for name, callees, force in (
        ('test_suite', ('pair', 'early'), True),
        ('external_caller', ('kernels__call_external',), True),
        ('stack_caller', ('kernels__stack_wrapper',), True),
        ('check_aggregate_result', ('kernels__updated_copy',), True),
        ('scalar_caller', ('kernels__scalar_leaf',), False),
        ('automatic_case', ('plain',), False),
        ('check_action', ('choose_action',), False),
        ('hinted_case', ('kernels__hinted',), False),
        ('fixed_field_guard', ('field_guard',), False),
        ('fixed_structure_transfer', ('transfer_fields',), False),
        ('fixed_null_guard', ('selected_word',), False),
        ('check_loop_wrapper', ('two_calls',), False),
        ('fixed_local_fields', ('local_field_update',), False),
        ('forward_parameter', ('copy_parameter',), False),
        ('copy_overlap_forced', ('copy_into_overlay_forced',), True),
        ('project_same', ('project',), False),
        ('project_distinct', ('project',), False),
        ('aliased_outputs', ('write_outputs',), False),
        ('guarded_direct_output', ('adjust_output',), False),
    ):
        body = re.search(rf'^_{name}:\n(.*?)^__size_{name} =', assembly, re.M | re.S)
        assert body, assembly
        inlined = automatic or force
        for callee in callees:
            assert (f'; inlined call: {name} {callee}' in body[1]) == inlined, body[1]
            assert transfers_to(body[1], f'_{callee}') == (not inlined), body[1]

    assert '\n_kernels__matches_state:' not in assembly, assembly
    stack = re.search(r'^_stack_caller:\n(.*?)^__size_stack_caller =', assembly, re.M | re.S)
    assert stack and 'jsr .loword(_read_inline_slot)' in stack[1], assembly

    if automatic:
        wrapper = re.search(r'^_check_loop_wrapper:\n(.*?)^__size_check_loop_wrapper =', assembly, re.M | re.S)
        assert wrapper and not re.search(r'^    eor (?!#)', wrapper[1], re.M), assembly
        outputs = re.search(r'^_aliased_outputs:\n(.*?)^__size_aliased_outputs =', assembly, re.M | re.S)
        assert outputs and 'lda #$0014\n' in outputs[1] and '    txa\n' not in outputs[1], assembly
        for name in ('project_same', 'project_distinct'):
            body = re.search(rf'^_{name}:\n(.*?)^__size_{name} =', assembly, re.M | re.S)
            assert body and not re.search(r'^    (?:tcs|mvn)\b', body[1], re.M), assembly


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--case', choices=['semantics', 'diagnostics', 'linkage', 'long-call',
                                      'forward-void', 'entry-value', 'forced-zir', 'aggregate-forward',
                                      'literal-guard', 'literal-loop', 'private-wrapper', 'aggregate-guards',
                                      'loop-fusion', 'loop-mask', 'literal-record-result', 'fixed-address'])
    args = ap.parse_args()
    OUT.mkdir(parents=True,exist_ok=True);report={}
    if not args.case or args.case=='semantics':
        for mode,flags in [('automatic',()),('disabled',('--no-inline',))]:
            assembly,digest=build(mode,KERNEL,SEMANTICS_DRIVER,flags)
            check_ir_inlining_assembly(assembly, mode == 'automatic')
            report[mode]=digest;print('PASS inline policies and semantics',mode,flush=True)
        host=OUT/'host.c';host.write_text(KERNEL+'\n'+SEMANTICS_DRIVER+'\n')
        exe=host.with_suffix('.exe');c.run([ROOT/'tools/msvc.cmd','/nologo','/std:c17','/O2','/Fo'+str(host.with_suffix('.obj')),'/Fe'+str(exe),host]);c.run([exe])
        print('PASS MSVC semantic reference',flush=True)
    if not args.case or args.case == 'entry-value':
        kernel = '''
void exit(int status);
unsigned entry_mode, observed_mode, writes[8];
unsigned *entry_pointer;

static void update_entry(void)
{
    if (entry_mode == 3) {
        writes[0] = 101;
        writes[1] = 102;
        writes[2] = 103;
        writes[3] = 104;
    } else {
        writes[4] = 105;
        writes[5] = 106;
        writes[6] = 107;
        writes[7] = 108;
    }
}

__noinline void set_entry(void)
{
    entry_mode = 3;
    update_entry();
}

static __forceinline void read_after_indirect_store(void)
{
    *entry_pointer = 11;
    observed_mode = entry_mode;
}

__noinline void set_alias(void)
{
    entry_mode = 3;
    read_after_indirect_store();
}

static unsigned entry_predicate(void)
{
    return entry_mode == 4;
}

__noinline unsigned check_entry_predicate(void)
{
    entry_mode = 4;
    if (entry_predicate()) {
        return 21;
    }

    return 6;
}

static void leave_program(void)
{
    exit(0);
}

__noinline void finish(unsigned skip)
{
    if (skip) {
        goto done;
    }

    leave_program();
    observed_mode = 17;
done:
    return;
}
'''
        driver = '''
extern unsigned entry_mode, observed_mode, writes[8];
extern unsigned *entry_pointer;
void set_entry(void), set_alias(void), finish(unsigned skip);
unsigned check_entry_predicate(void);

int main(void)
{
    set_entry();
    if (writes[0] != 101 || writes[3] != 104 || writes[4] != 0 || entry_mode != 3) {
        return 1;
    }

    if (check_entry_predicate() != 21 || entry_mode != 4) {
        return 5;
    }

    entry_pointer = &entry_mode;
    set_alias();
    if (entry_mode != 11 || observed_mode != 11) {
        return 2;
    }

    finish(1);
    if (observed_mode != 11) {
        return 3;
    }

    finish(0);
    return 4;
}
'''
        for name, flags in [('entry-value', ()), ('entry-value-disabled', ('--no-inline',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            entry = re.search(r'^_set_entry:\n(.*?)^__size_set_entry =', assembly, re.M | re.S)[1]
            finish = re.search(r'^_finish:\n(.*?)^__size_finish =', assembly, re.M | re.S)[1]
            predicate = re.search(r'^_check_entry_predicate:\n(.*?)^__size_check_entry_predicate =',
                                  assembly, re.M | re.S)[1]

            assert transfers_to(entry, '_kernels__update_entry') == bool(flags), entry
            assert transfers_to(finish, '_kernels__leave_program') == bool(flags), finish
            assert transfers_to(finish, '_exit') != bool(flags), finish
            assert transfers_to(predicate, '_kernels__entry_predicate') == bool(flags), predicate
            if not flags:
                assert 'lda a:.loword(_entry_mode)' not in entry, entry
                assert 'lda a:.loword(_entry_mode)' not in predicate, predicate

        print('PASS inline entry stores, possible aliases and termination wrappers', flush=True)
    if not args.case or args.case == 'forced-zir':
        kernel = '''
struct Packet {
    unsigned words[12];
};

static __forceinline unsigned update_copy(struct Packet copy, unsigned *observed)
{
    copy.words[0] += copy.words[11];
    *observed = copy.words[0];
    return copy.words[11];
}

static __forceinline unsigned long long with_nop(unsigned long long x)
{
    __asm("nop");
    return (x << 3) ^ 0x2468ULL;
}

__noinline unsigned forced_packet(void)
{
    struct Packet packet = {{3, 5}};
    unsigned result;

    packet.words[11] = 7;
    result = update_copy(packet, &packet.words[1]);
    return result + packet.words[0] * 100 + packet.words[1];
}

__noinline unsigned long long forced_wide(unsigned long long x)
{
    return with_nop(x);
}
'''
        driver = '''
unsigned forced_packet(void);
unsigned long long forced_wide(unsigned long long x);
volatile unsigned long long wide_input = 0x1230000000000004ULL;

int main(void)
{
    if (forced_packet() != 317) {
        return 1;
    }

    return forced_wide(wide_input) != 0x9180000000002448ULL;
}
'''
        assembly, report['forced-zir'] = build('forced-zir', kernel, driver, ('--no-inline',))
        for caller, callee in [('forced_packet', 'update_copy'), ('forced_wide', 'with_nop')]:
            body = re.search(rf'^_{caller}:\n(.*?)^__size_{caller} =', assembly, re.M | re.S)[1]

            assert f'; inlined call: {caller} kernels__{callee}' in body, body
            if caller == 'forced_wide':
                assert re.search(r'^\s+nop\s*$', body, re.M), body

        print('PASS forced ZIR expansion of aggregate copies, wide values and inline assembly', flush=True)
    if not args.case or args.case == 'literal-guard':
        kernel = '''
volatile unsigned visits, last_value, argument_reads;

__noinline unsigned visit(unsigned value)
{
    ++visits;
    last_value = value;
    return value + visits;
}

static unsigned guarded_token(unsigned enabled, unsigned value)
{
    if (enabled) {
        visit(1);
        visit(2);
        visit(3);
        visit(4);
        visit(5);
        visit(6);
        visit(7);
        visit(8);
    }

    return visit(value);
}

__noinline unsigned fixed_guard_token(unsigned value)
{
    return guarded_token((++argument_reads, 0), value);
}

__noinline unsigned runtime_guard_token(unsigned selector, unsigned value)
{
    return guarded_token(selector, value);
}
'''
        driver = '''
extern volatile unsigned visits, last_value, argument_reads;
unsigned fixed_guard_token(unsigned value);
unsigned runtime_guard_token(unsigned selector, unsigned value);
volatile unsigned selector;

int main(void)
{
    if (fixed_guard_token(20) != 21 || visits != 1 || last_value != 20 || argument_reads != 1) {
        return 1;
    }

    if (runtime_guard_token(selector, 100) != 102 || visits != 2 || last_value != 100) {
        return 2;
    }

    selector = 1;
    return runtime_guard_token(selector, 40) != 51 || visits != 11 || last_value != 40;
}
'''
        for name, flags in [('literal-guard', ()), ('literal-guard-disabled', ('--no-inline',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            fixed = re.search(r'^_fixed_guard_token:\n(.*?)^__size_fixed_guard_token =',
                              assembly, re.M | re.S)[1]
            runtime = re.search(r'^_runtime_guard_token:\n(.*?)^__size_runtime_guard_token =',
                                assembly, re.M | re.S)[1]

            assert transfers_to(runtime, '_kernels__guarded_token'), runtime
            assert transfers_to(fixed, '_kernels__guarded_token') == bool(flags), fixed
            if not flags:
                assert '; inlined call: fixed_guard_token kernels__guarded_token' in fixed, fixed
                assert len(re.findall(r'\b(?:jsr|jmp) \.loword\(_visit\)', fixed)) == 1, fixed

        print('PASS literal entry guard with a runtime argument and observable work', flush=True)
    if not args.case or args.case == 'literal-loop':
        kernel = '''
unsigned *words;

static void update_words(unsigned count)
{
    unsigned i = 0;

    do {
        words[i] ^= i + 2;
        ++i;
    } while (i < count);
}

void update_short(void)
{
    update_words(3);
}

void update_first(void)
{
    update_words(0);
}

void update_long(void)
{
    update_words(80);
}

void update_runtime(unsigned count)
{
    update_words(count);
}
'''
        driver = '''
extern unsigned *words;
void update_short(void), update_first(void), update_long(void);
void update_runtime(unsigned count);
static unsigned data[80] = {12, 9, 5};
volatile unsigned count = 2;

int main(void)
{
    words = data;
    update_short();
    if (data[0] != 14 || data[1] != 10 || data[2] != 1 || data[3] != 0) {
        return 1;
    }

    update_first();
    if (data[0] != 12 || data[1] != 10) {
        return 2;
    }

    update_long();
    if (data[0] != 14 || data[1] != 9 || data[2] != 5 || data[3] != 5 || data[79] != 81) {
        return 3;
    }

    update_runtime(count);
    return data[0] != 12 || data[1] != 10 || data[2] != 5;
}
'''
        for name, flags in [('literal-loop', ()), ('literal-loop-disabled', ('--no-loop-unroll',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            for caller in ('update_short', 'update_first', 'update_long', 'update_runtime'):
                body = re.search(rf'^_{caller}:\n(.*?)^__size_{caller} =', assembly, re.M | re.S)[1]
                expanded = not flags and caller in ('update_short', 'update_first')

                assert transfers_to(body, '_kernels__update_words') != expanded, body
                if expanded:
                    assert f'; inlined call: {caller} kernels__update_words' in body, body
                    assert not re.search(r'^\s+b(?:cc|cs|eq|mi|ne|pl|vc|vs|ra|rl)\b', body, re.M), body

        print('PASS literal pointer write loops and the unrolling limit', flush=True)
    if not args.case or args.case == 'private-wrapper':
        kernel = '''
volatile unsigned total, argument_reads;

static void only_once(unsigned limit)
{
    unsigned i;

    for (i = 0; i < limit; ++i) {
        total += i + 1;
    }
}

void wrapped_once(unsigned limit)
{
    only_once((++argument_reads, limit));
}

static void shared_loop(unsigned limit)
{
    while (limit--) {
        ++total;
    }
}

void wrapped_shared_a(unsigned limit)
{
    shared_loop(limit);
}

void wrapped_shared_b(unsigned limit)
{
    shared_loop(limit);
}

static void addressable_loop(unsigned limit)
{
    while (limit--) {
        total += 2;
    }
}

void (*volatile saved_loop)(unsigned) = addressable_loop;

void wrapped_addressable(unsigned limit)
{
    addressable_loop(limit);
}
'''
        driver = '''
extern volatile unsigned total, argument_reads;
extern void (*volatile saved_loop)(unsigned);
void wrapped_once(unsigned limit);
void wrapped_shared_a(unsigned limit);
void wrapped_shared_b(unsigned limit);
void wrapped_addressable(unsigned limit);
void exit(int status);

volatile unsigned limit = 3;

static void run_checks(void)
{
    wrapped_once(limit);
    if (total != 6 || argument_reads != 1) {
        exit(1);
    }

    wrapped_shared_a(limit);
    wrapped_shared_b(2);
    if (total != 11) {
        exit(2);
    }

    wrapped_addressable(1);
    saved_loop(2);
    if (total != 17) {
        exit(3);
    }
}

int main(void)
{
    run_checks();
    return 0;
}
'''
        for name, flags in [('private-wrapper', ()), ('private-wrapper-disabled', ('--no-inline',))]:
            directory, report[name] = build_allocated(name, kernel, driver, 1, flags)
            for source in ('kernels', 'driver'):
                c.run([ROOT / 'build/zicc.exe', directory / f'{source}.c', '-o',
                       directory / f'{source}.s', *flags])

            assembly = (directory / 'kernels.s').read_text()
            for caller, callee in [('wrapped_once', 'only_once'), ('wrapped_shared_a', 'shared_loop'),
                                   ('wrapped_shared_b', 'shared_loop'), ('wrapped_addressable', 'addressable_loop')]:
                body = re.search(rf'^_{caller}:\n(.*?)^__size_{caller} =', assembly, re.M | re.S)[1]
                expanded = not flags and caller == 'wrapped_once'

                assert transfers_to(body, f'_kernels__{callee}') != expanded, body
                assert (f'; inlined call: {caller} kernels__{callee}' in body) == expanded, body

            assert ('\n_kernels__only_once:\n' in assembly) == bool(flags), assembly
            entry = (directory / 'driver.s').read_text()
            body = re.search(r'^_main:\n(.*?)^__size_main =', entry, re.M | re.S)[1]

            assert transfers_to(body, '_driver__run_checks') == bool(flags), body
            assert ('; inlined call: main driver__run_checks' in body) == (not flags), body

        print('PASS private terminal wrappers preserve runtime arguments and shared call targets', flush=True)
    if not args.case or args.case == 'aggregate-guards':
        checks = ''.join(f'    if (record.first == {value}) {{\n        unexpected();\n    }}\n'
                         for value in range(1, 19))
        kernel = '''
struct GuardRecord {
    unsigned first, second, padding[4];
};

struct GuardRecord original;
volatile unsigned visits;

__noinline void mutate_original(void)
{
    visits = visits * 10 + 1;
    original.second = 0;
}

__noinline void note_second(void)
{
    visits = visits * 10 + 2;
}

static void guarded(struct GuardRecord record)
{
    if (record.first == 1) {
        mutate_original();
    }

    if (record.second == 2) {
        note_second();
    }
}

void check_snapshot(unsigned first, unsigned second)
{
    original.first = first;
    original.second = second;
    guarded(original);
}

__noinline void unexpected(void)
{
    ++visits;
}

static void many_guards(struct GuardRecord record)
{
''' + checks + '''}

__noinline void modify_field(struct GuardRecord *record, unsigned val)
{
    record->first = val;
}

void check_known_record(void)
{
    struct GuardRecord record = {0};

    many_guards(record);
}

void check_modified_record(unsigned val)
{
    struct GuardRecord record = {0};

    modify_field(&record, val);
    many_guards(record);
}

static unsigned unrelated_store(struct GuardRecord record)
{
    visits = record.first;
    return record.second;
}

unsigned check_local_record(unsigned value)
{
    struct GuardRecord record = {0};

    record.first = value;
    record.second = value + 5;
    return unrelated_store(record);
}
'''
        driver = '''
extern volatile unsigned visits;
void check_snapshot(unsigned first, unsigned second);
void check_known_record(void);
void check_modified_record(unsigned val);
unsigned check_local_record(unsigned value);

int main(void)
{
    check_snapshot(1, 2);
    if (visits != 12) {
        return 1;
    }

    check_snapshot(3, 2);
    if (visits != 122) {
        return 2;
    }

    check_known_record();
    if (visits != 122) {
        return 3;
    }

    check_modified_record(13);
    if (visits != 123) {
        return 4;
    }

    return check_local_record(61) != 66 || visits != 61;
}
'''
        for name, flags in [('aggregate-guards', ()), ('aggregate-guards-disabled', ('--no-inline',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            for caller, callee, selected in [('check_snapshot', 'guarded', True),
                                             ('check_known_record', 'many_guards', True),
                                             ('check_modified_record', 'many_guards', False),
                                             ('check_local_record', 'unrelated_store', True)]:
                body = re.search(rf'^_{caller}:\n(.*?)^__size_{caller} =', assembly, re.M | re.S)[1]
                expanded = not flags and selected

                assert transfers_to(body, f'_kernels__{callee}') != expanded, body
                assert (f'; inlined call: {caller} kernels__{callee}' in body) == expanded, body

                if expanded:
                    assert not re.search(r'^    (?:tcs|mvn)\b', body, re.M), body
                    if caller == 'check_known_record':
                        assert not transfers_to(body, '_unexpected'), body

        print('PASS aggregate guard snapshots, constant guards and unknown writes', flush=True)
    if not args.case or args.case == 'fixed-address':
        kernel = '''
struct Flags {
    unsigned preserved : 12;
    unsigned mode : 4;
};

struct Flags flags;
unsigned previous_mode;

void update_mode(struct Flags *target, unsigned mode)
{
    previous_mode = target->mode;
    target->mode = mode;
}

void set_fixed_mode(unsigned mode)
{
    update_mode(&flags, mode);
}

void set_runtime_mode(struct Flags *target, unsigned mode)
{
    update_mode(target, mode);
}

unsigned touch_bytes(unsigned char *bytes, unsigned step)
{
    bytes[1] += step;
    bytes[2] ^= bytes[1];
    bytes[0] += bytes[2];
    bytes[1] ^= bytes[0];
    return (bytes[1] + bytes[2]) ^ bytes[0];
}

unsigned use_local_bytes(unsigned step)
{
    unsigned char bytes[4] = {1, 5, 12, 9};
    unsigned result = touch_bytes(bytes, step);

    return result + bytes[1] + bytes[0];
}
'''
        driver = '''
struct Flags {
    unsigned preserved : 12;
    unsigned mode : 4;
};

extern struct Flags flags;
extern unsigned previous_mode;
void set_fixed_mode(unsigned);
void set_runtime_mode(struct Flags *, unsigned);
unsigned use_local_bytes(unsigned);

int main(void)
{
    struct Flags other = {0x246, 3};

    flags.preserved = 0xace;
    flags.mode = 1;
    set_fixed_mode(19);
    if (flags.preserved != 0xace || flags.mode != 3 || previous_mode != 1) {
        return 1;
    }

    set_runtime_mode(&other, 12);
    if (other.preserved != 0x246 || other.mode != 12 || previous_mode != 3 || flags.mode != 3) {
        return 2;
    }

    return use_local_bytes(6) != 13 || use_local_bytes(255) != 50;
}
'''
        for name, flags in [('fixed-address', ()), ('fixed-address-disabled', ('--no-inline',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            fixed = re.search(r'^_set_fixed_mode:\n(.*?)^__size_set_fixed_mode =', assembly, re.M | re.S)[1]
            dynamic = re.search(r'^_set_runtime_mode:\n(.*?)^__size_set_runtime_mode =', assembly, re.M | re.S)[1]
            local = re.search(r'^_use_local_bytes:\n(.*?)^__size_use_local_bytes =', assembly, re.M | re.S)[1]

            assert transfers_to(fixed, '_update_mode') == bool(flags), fixed
            assert transfers_to(dynamic, '_update_mode'), dynamic
            assert transfers_to(local, '_touch_bytes') == bool(flags), local

            if not flags:
                assert '; inlined call: set_fixed_mode update_mode' in fixed, fixed
                assert 'a:.loword(_flags' in fixed and not re.search(r'^    \w+ \(', fixed, re.M), fixed
                assert '; inlined call: use_local_bytes touch_bytes' in local, local

        print('PASS fixed bit-field addresses, runtime pointers and direct local arrays', flush=True)
    if not args.case or args.case == 'literal-record-result':
        kernel = '''
struct Word {
    unsigned value;
};

struct Word output;
unsigned calls;

struct Word make_word(unsigned input)
{
    struct Word result;

    result.value = input * 3 + 2;
    return result;
}

static struct Word make_counted(unsigned input)
{
    struct Word result;

    ++calls;
    result.value = input * 3 + 2;
    return result;
}

unsigned fixed_record(void)
{
    output = make_word(7);
    return output.value;
}

unsigned counted_record(void)
{
    output = make_counted(9);
    return output.value;
}
'''
        driver = '''
struct Word {
    unsigned value;
};

extern struct Word output;
extern unsigned calls;
struct Word make_word(unsigned);
unsigned fixed_record(void), counted_record(void);

int main(void)
{
    struct Word dynamic;

    if (fixed_record() != 23 || output.value != 23 || calls) {
        return 1;
    }

    if (counted_record() != 29 || output.value != 29 || calls != 1) {
        return 2;
    }

    dynamic = make_word(12);
    return dynamic.value != 38 || calls != 1;
}
'''
        for name, flags in [('literal-record-result', ()), ('literal-record-result-disabled', ('--no-inline',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            fixed = re.search(r'^_fixed_record:\n(.*?)^__size_fixed_record =', assembly, re.M | re.S)[1]
            counted = re.search(r'^_counted_record:\n(.*?)^__size_counted_record =', assembly, re.M | re.S)[1]

            assert transfers_to(fixed, '_make_word') == bool(flags), fixed
            assert transfers_to(counted, '_kernels__make_counted'), counted
            assert re.search(r'^_make_word:$', assembly, re.M), assembly

            if not flags:
                assert '; inlined call: fixed_record make_word' in fixed, fixed
                assert '    lda #$0017\n    sta a:.loword(_output)\n    rts\n' in fixed, fixed

        print('PASS constant aggregate result and retained observable work', flush=True)
    if not args.case or args.case == 'loop-mask':
        kernel = '''
unsigned out_a[16], out_b[16], out_c[16], out_d[16];
unsigned completed;

void masked_scan(unsigned count, unsigned mask)
{
    for (unsigned i = 0; i < count; ++i) {
        if (mask & 1) {
            out_a[i] = i + 10;
        }

        if (mask & 2) {
            out_b[i] = i + 20;
        }

        if (mask & 4) {
            out_c[i] = i + 30;
        }

        if (mask & 8) {
            out_d[i] = i + 40;
        }
    }
}

void scan_fixed(unsigned count)
{
    masked_scan(count, 5);
    completed = count;
}
'''
        driver = '''
extern unsigned out_a[16], out_b[16], out_c[16], out_d[16], completed;
void scan_fixed(unsigned);
void masked_scan(unsigned, unsigned);

int main(void)
{
    unsigned i;

    scan_fixed(0);
    if (completed || out_a[0] || out_b[0] || out_c[0] || out_d[0]) {
        return 1;
    }

    scan_fixed(8);
    for (i = 0; i < 8; ++i) {
        if (out_a[i] != i + 10 || out_b[i] || out_c[i] != i + 30 || out_d[i]) {
            return 2;
        }
    }

    if (completed != 8 || out_a[8] || out_c[8]) {
        return 3;
    }

    masked_scan(6, 10);
    for (i = 0; i < 8; ++i) {
        if (out_a[i] != i + 10 || out_b[i] != (i < 6 ? i + 20 : 0) ||
            out_c[i] != i + 30 || out_d[i] != (i < 6 ? i + 40 : 0)) {
            return 4;
        }
    }

    return 0;
}
'''
        for name, flags in [('loop-mask', ()), ('loop-mask-disabled', ('--no-inline',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            fixed = re.search(r'^_scan_fixed:\n(.*?)^__size_scan_fixed =', assembly, re.M | re.S)[1]
            dynamic = re.search(r'^_masked_scan:\n(.*?)^__size_masked_scan =', assembly, re.M | re.S)[1]

            assert transfers_to(fixed, '_masked_scan') == bool(flags), fixed
            for output in ('out_a', 'out_b', 'out_c', 'out_d'):
                assert f'(_{output})' in dynamic, dynamic

            if not flags:
                assert '; inlined call: scan_fixed masked_scan' in fixed, fixed
                assert '(_out_a)' in fixed and '(_out_c)' in fixed, fixed
                assert '(_out_b)' not in fixed and '(_out_d)' not in fixed, fixed

        print('PASS loop specialization for fixed and runtime masks', flush=True)
    if not args.case or args.case == 'loop-fusion':
        kernel = '''
unsigned inputs[9] = {1, 4, 7, 9, 13, 22, 36, 41, 48};
unsigned first[9], second[9];
unsigned extra_left[9], extra_right[9];
volatile unsigned barrier;

static void fill_first(unsigned count)
{
    unsigned i;

    for (i = 0; i < count; ++i) {
        first[i] = inputs[i] + 3;
    }
}

void independent(unsigned count)
{
    unsigned i;

    fill_first(count);
    for (i = 0; i < count; ++i) {
        second[i] = inputs[i] ^ 5;
    }

    for (i = 0; i < count; ++i) {
        extra_left[i] = inputs[i] + 17;
    }
}

void dependent(unsigned count)
{
    unsigned i;

    fill_first(count);
    for (i = 0; i < count; ++i) {
        second[i] = first[i + 1];
    }

    ++barrier;
    for (i = 0; i < count; ++i) {
        extra_left[i] = inputs[i] + 11;
    }

    for (i = 0; i < count; ++i) {
        extra_right[i] = inputs[i] + 13;
    }
}
'''
        driver = '''
extern unsigned inputs[9], first[9], second[9], extra_left[9], extra_right[9];
void independent(unsigned);
void dependent(unsigned);
extern volatile unsigned barrier;

int main(void)
{
    unsigned i;

    first[0] = 88;
    second[0] = 99;
    independent(0);
    if (first[0] != 88 || second[0] != 99) {
        return 1;
    }

    independent(8);
    for (i = 0; i < 8; ++i) {
        if (first[i] != inputs[i] + 3 || second[i] != (inputs[i] ^ 5) ||
            extra_left[i] != inputs[i] + 17) {
            return 2;
        }

        first[i] = 0;
    }

    first[8] = 177;
    dependent(8);
    if (barrier != 1 || second[7] != 177) {
        return 3;
    }

    for (i = 0; i < 8; ++i) {
        if (second[i] != first[i + 1] || extra_left[i] != inputs[i] + 11 ||
            extra_right[i] != inputs[i] + 13) {
            return 4;
        }
    }

    return 0;
}
'''
        for name, flags in [('loop-fusion', ()), ('loop-fusion-disabled', ('--no-inline',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            for caller in ('independent', 'dependent'):
                body = re.search(rf'^_{caller}:\n(.*?)^__size_{caller} =', assembly, re.M | re.S)[1]
                expanded = not flags and caller == 'independent'

                assert transfers_to(body, '_kernels__fill_first') != expanded, body
                assert (f'; inlined call: {caller} kernels__fill_first' in body) == expanded, body

                if expanded:
                    labels = {label[1]: label.start() for label in re.finditer(r'^(\w+) = \*$', body, re.M)}
                    branches = re.finditer(r'^    b(?:cc|cs|eq|ne|mi|pl|vc|vs|ra) (\w+)$', body, re.M)
                    assert sum(labels.get(branch[1], len(body)) < branch.start() for branch in branches) == 1, body

        print('PASS inlined loop fusion and cross-iteration dependence', flush=True)

        kernel = '''
unsigned char active[128], sprites[544], saved[128];
unsigned used;

static void hide_active(unsigned start, unsigned end)
{
    for (unsigned i = start; i < end; ++i) {
        if (active[i]) {
            unsigned at = used++;

            saved[at] = sprites[i * 4 + 1];
            sprites[i * 4 + 1] = 240;
        }
    }
}

void hide_and_clear_size(unsigned start, unsigned end)
{
    hide_active(start, end);
    for (unsigned i = start; i < end; ++i) {
        if (active[i]) {
            sprites[512 + i / 4] &= ~(2u << ((i % 4) * 2));
        }
    }
}
'''
        driver = '''
extern unsigned char active[128], sprites[544], saved[128];
extern unsigned used;
void hide_and_clear_size(unsigned, unsigned);

int main(void)
{
    active[1] = 1;
    active[3] = 1;
    sprites[5] = 75;
    sprites[13] = 95;
    sprites[512] = 255;
    hide_and_clear_size(1, 4);
    if (used != 2 || saved[0] != 75 || saved[1] != 95 ||
        sprites[5] != 240 || sprites[9] != 0 || sprites[13] != 240 || sprites[512] != 119) {
        return 1;
    }

    used = 127;
    sprites[13] = 91;
    sprites[512] = 255;
    hide_and_clear_size(3, 4);
    if (used != 128 || saved[127] != 91 || sprites[13] != 240 || sprites[512] != 127) {
        return 2;
    }

    hide_and_clear_size(4, 3);
    return used != 128;
}
'''
        for name, flags in [('guarded-loop-fusion', ()), ('guarded-loop-fusion-disabled', ('--no-inline',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            body = re.search(r'^_hide_and_clear_size:\n(.*?)^__size_hide_and_clear_size =', assembly, re.M | re.S)[1]

            assert transfers_to(body, '_kernels__hide_active') == bool(flags), body
            assert ('; inlined call: hide_and_clear_size kernels__hide_active' in body) != bool(flags), body

            if not flags:
                assert body.count('a:.loword(_active),') == 1, body

        print('PASS guarded loop fusion with a runtime start and append counter', flush=True)
    if not args.case or args.case == 'aggregate-forward':
        kernel = '''
struct Pair {
    unsigned a;
    unsigned b;
};

struct Pair pairs[2] = {{2, 3}, {7, 8}};
unsigned evaluation_order;

static __noinline struct Pair *take(unsigned tag)
{
    evaluation_order = evaluation_order * 10 + tag;
    return &pairs[tag - 1];
}

static __noinline unsigned take_bias(void)
{
    evaluation_order = evaluation_order * 10 + 3;
    return 9;
}

__noinline unsigned consume_pair(struct Pair first, unsigned bias, struct Pair second)
{
    ++first.a;
    return first.a * 100 + second.b * 10 + bias;
}

static unsigned forward_pair(struct Pair first, struct Pair second, unsigned bias)
{
    return consume_pair(second, bias, first);
}

__noinline unsigned check_forward_pair(void)
{
    evaluation_order = 0;
    return forward_pair(*take(1), *take(2), take_bias());
}
'''
        driver = '''
struct Pair {
    unsigned a;
    unsigned b;
};

extern struct Pair pairs[2];
extern unsigned evaluation_order;
unsigned check_forward_pair(void);

int main(void)
{
    if (check_forward_pair() != 839 || evaluation_order != 321) {
        return 1;
    }

    return pairs[1].a != 7;
}
'''
        for name, flags in [('aggregate-forward', ()), ('aggregate-forward-disabled', ('--no-inline',))]:
            assembly, report[name] = build(name, kernel, driver, flags)
            body = re.search(r'^_check_forward_pair:\n(.*?)^__size_check_forward_pair =',
                             assembly, re.M | re.S)[1]

            assert transfers_to(body, '_kernels__forward_pair') == bool(flags), body
            assert transfers_to(body, '_consume_pair') != bool(flags), body
            if not flags:
                assert '; inlined call: check_forward_pair kernels__forward_pair' in body, body

        print('PASS aggregate forwarding and right-to-left evaluation', flush=True)
    if not args.case or args.case=='diagnostics':
        fixtures=[('conflict','__forceinline __noinline int f(int x){return x;}','conflicts'),
          ('missing','__forceinline int f(int);int main(void){return f(1);}','not available'),
          ('recursive','__forceinline int f(int x){return x?f(x-1):0;}','recursive'),
          ('mutual','__forceinline int f(int);int g(int x){return f(x);}int f(int x){return g(x);}','recursive'),
          ('switch','__forceinline int f(int x){switch(x){case 1:return 3;default:return 4;}}int main(void){return f(0);}','switch bodies'),
          ('variadic','__forceinline int f(int x,...){return x;}int main(void){return f(1,2);}','variadic'),
          ('object','inline int x;','require a function'),
          ('pointer_object','int * __attribute__((noinline)) x;','require a function'),
          ('pointer_conflict','__forceinline int * __attribute__((noinline)) f(void);','conflicts')]
        depth = '__forceinline int f0(int x){return x+1;}'
        depth += ''.join(f'__forceinline int f{i}(int x){{return f{i-1}(x)+1;}}'
                         for i in range(1, 10))
        fixtures.append(('depth', depth + 'int main(void){return f9(1);}', 'inline depth limit'))
        for name,source,message in fixtures:
            path=OUT/(name+'.c');path.write_text(source)
            r=c.run([ROOT/'build/zicc.exe',path,'-o',path.with_suffix('.s')],expected=1)
            assert message in r.stderr,(name,r.stderr);report[name]=r.stderr
            print('PASS inline diagnostic',name,flush=True)
    if not args.case or args.case=='linkage':
        kernel='''static int value;
int * __attribute__((noinline)) first(int n){value=n;return &value;}
int * (__attribute__((noinline)) second(int n)){return first(n+1);}
int * __attribute__((noinline)) third(void), *plain_pointer;
int * third(void){return second(41);}
int read(void){return *third();}'''
        assembly,report['pointer-attributes']=build('pointer-attributes',kernel,
            'int read(void);int main(void){return read()!=42;}')
        for name in ('first','second','third'):
            assert transfers_to(assembly,'_'+name),name
        kernel='inline int local(int x){return x+1;} __noinline int use(int x){return local(x);}'
        for mode,flags,expected in [('substitute',(),4),('external',('--no-inline',),10)]:
            assembly,digest=build('link-'+mode,kernel,f'int local(int x){{return x+7;}}int use(int);int main(void){{return use(3)!={expected};}}',flags)
            assert '\n_local:' not in assembly
            assert ('.import _local' in assembly)==(mode=='external')
            report['link-'+mode]=digest
        for name,prefix,suffix in [('extern','extern inline',''),('prior','inline','extern int local(int);')]:
            assembly,digest=build('link-'+name,prefix+' int local(int x){return x+1;}'+suffix,'int local(int);int main(void){return local(3)!=4;}',('--no-inline',))
            assert '.export _local' in assembly;report['link-'+name]=digest
        print('PASS ISO external-inline/linkage and fallback definitions',flush=True)
    if not args.case or args.case=='long-call':
        _, report['long-call'] = build_allocated('long-call', KERNEL, SEMANTICS_DRIVER, 4)
        print('PASS inline expansion with stage-4 JSL/RTL ABI',flush=True)
    if not args.case or args.case=='forward-void':
        kernel='''int count;__forceinline void step(void);__forceinline int loop(int);
__noinline int forward_entry(int n){return loop(n);}
__forceinline int loop(int n){int i;for(i=0;i<4;step()){if(i==n)return i;i++;}return 9;}
__forceinline void step(void){count++;}
static unsigned bounded_loop(unsigned n){
    unsigned result=0;while(n){for(unsigned i=1;i<=3;++i)result+=i;--n;}
    return result;
}
unsigned short_literal_loop(void){return bounded_loop(3);}
unsigned long_literal_loop(void){return bounded_loop(80);}
static int literal_switch(int selector)
{
    switch (selector) {
    case -7:
        return 23;
    case 3:
        return 11;
    default:
        return 17;
    }
}
int fixed_switch(void)
{
    return literal_switch(-7) + literal_switch(12);
}

static unsigned update_switch(unsigned selector)
{
    switch (selector) {
    case 1:
        ++count;
        return 5;
    case 2:
        count += 2;
        return 8;
    default:
        count += 4;
        return 13;
    }
}

static unsigned add_one(unsigned value)
{
    return value + 1;
}

unsigned fixed_effectful_switch(unsigned value)
{
    return update_switch((count += 10, 1)) + add_one(value);
}

unsigned dynamic_switch(unsigned selector)
{
    return update_switch(selector);
}'''
        driver='''int forward_entry(int);extern int count;
unsigned short_literal_loop(void),long_literal_loop(void);
int fixed_switch(void);
unsigned fixed_effectful_switch(unsigned value), dynamic_switch(unsigned selector);
volatile unsigned test_selector = 2;
int main(void){
    if(forward_entry(2)!=2||count!=2)return 1;
    count=0;if(forward_entry(0)!=0||count!=0)return 2;
    if(fixed_switch()!=40)return 3;
    if(fixed_effectful_switch(4)!=10||count!=11)return 4;
    if(dynamic_switch(test_selector)!=8||count!=13)return 5;
    return short_literal_loop()!=18||long_literal_loop()!=480;
}'''
        assembly,report['forward-void']=build('forward-void',kernel,driver)
        entry = re.search(r'^_forward_entry:\n(.*?)^__size_forward_entry =', assembly, re.M | re.S)
        assert entry, assembly
        for callee in ('loop', 'step'):
            assert f'; inlined call: forward_entry {callee}' in entry[1], entry[1]
            assert not transfers_to(entry[1], f'_{callee}'), entry[1]

        fixed = re.search(r'^_fixed_switch:\n(.*?)^__size_fixed_switch =', assembly, re.M | re.S)
        assert fixed and 'lda #$0028\n' in fixed[1], assembly
        assert fixed[1].count('inlined call: fixed_switch kernels__literal_switch') == 2, fixed[1]
        assert not transfers_to(fixed[1], '_kernels__literal_switch'), fixed[1]
        effectful = re.search(r'^_fixed_effectful_switch:\n(.*?)^__size_fixed_effectful_switch =',
                              assembly, re.M | re.S)[1]
        dynamic = re.search(r'^_dynamic_switch:\n(.*?)^__size_dynamic_switch =', assembly, re.M | re.S)[1]

        assert '; inlined call: fixed_effectful_switch kernels__update_switch' in effectful, effectful
        assert '; inlined call: fixed_effectful_switch kernels__add_one' in effectful, effectful
        assert transfers_to(dynamic, '_kernels__update_switch'), dynamic
        short=assembly.split('_short_literal_loop:\n',1)[1].split('__size_short_literal_loop',1)[0]
        long=assembly.split('_long_literal_loop:\n',1)[1].split('__size_long_literal_loop',1)[0]
        assert 'lda #$0012\n' in short and not transfers_to(short,'_kernels__bounded_loop'),short
        assert transfers_to(long,'_kernels__bounded_loop'),long
        guarded_kernel = '''
volatile unsigned changes, argument_reads, entry_visits, threshold;
void fill_words(unsigned *words, int count);
void observed_guard(unsigned *words, int count);

__noinline int checked_guards(void)
{
    unsigned data[4] = {8, 9, 10, 11};

    fill_words(data, 0);
    fill_words(data, 1);
    fill_words(data, (argument_reads++, 1));
    fill_words(data, threshold);
    observed_guard(data, 0);
    return data[0] == 8 && data[1] == 16 && data[2] == 17 && data[3] == 11;
}

void fill_words(unsigned *words, int count)
{
    int i;

    for (i = 1; i < count; ++i) {
        words[i] += 7;
        ++changes;
    }
}

void observed_guard(unsigned *words, int count)
{
    ++entry_visits;

    if (count > 1) {
        ++words[0];
    }
}
'''
        guarded_driver = '''
extern volatile unsigned changes, argument_reads, entry_visits, threshold;
int checked_guards(void);

int main(void)
{
    threshold = 3;
    return !checked_guards() || changes != 2 || argument_reads != 1 || entry_visits != 1;
}
'''
        for mode, flags, expected in [('automatic', (), 1), ('disabled', ('--no-inline',), 4)]:
            name = 'guarded-arguments-' + mode
            guarded, report[name] = build(name, guarded_kernel, guarded_driver, flags)
            assert guarded.count('    jsr .loword(_fill_words)') == expected, guarded

        print('PASS forward definitions, void loop steps and early exits',flush=True)
    report['inputs']={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [ROOT/'build/zicc.exe',ROOT/'src/codegen/inline.inc',Path(__file__)]}
    (OUT/('results-'+(args.case or 'all')+'.json')).write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':main()
